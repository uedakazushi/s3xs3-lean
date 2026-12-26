#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD
cache=$root/.lake/cloud
cmp lean-toolchain Bridge/lean-toolchain
version=$(sed 's/.*:v//' lean-toolchain)
export PATH="$cache/lean-$version-linux/bin:$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
core() { lake --packages="$cache/core.json" "$@"; }
bridge() (
  cd Bridge
  # A full private import of Final can exceed Linux's default 65530 mappings.
  # Keep every proof file, including the .olean.private parts, in the search path.
  if [[ ${1:-} == env && -r /proc/sys/vm/max_map_count ]] &&
     (( $(< /proc/sys/vm/max_map_count) < 80000 )) &&
     [[ (${2:-} == leanchecker && ${!#} == Final) ||
        (${2:-} == lean && ${3:-} == --stdin) ]]; then
    shift
    set -- env python3 ../scripts/lean_oleans.py "$@"
  fi
  lake --packages="$cache/bridge.json" "$@"
)
if [[ ${1:-} == setup || ${1:-} == maintain ]]; then
  mkdir -p "$cache"
  if ! lean --version 2>/dev/null | grep -Fq "version $version,"; then
    command -v zstd >/dev/null || { apt-get update && apt-get install -y zstd; }
    tmp=$(mktemp -d "$cache/install.XXXXXX")
    trap 'rm -rf "$tmp"' EXIT
    asset="lean-$version-linux"
    curl -fsSL --retry 3 "https://github.com/leanprover/lean4/releases/download/v$version/$asset.tar.zst" -o "$tmp/lean.zst"
    tar --zstd -xf "$tmp/lean.zst" -C "$tmp"
    mv "$tmp/$asset" "$cache/"
    hash -r
  fi
  python3 scripts/cloud_deps.py > "$cache/imports"
  mapfile -t modules < "$cache/imports"
  key=$(sha256sum lean-toolchain lake-manifest.json Bridge/lake-manifest.json "$cache/imports" "$cache/core.json" "$cache/bridge.json" | sha256sum)
  if [[ $1 == setup || ! -f "$cache/ready" || $(cat "$cache/ready") != "$key" ]]; then
    core exe cache get "${modules[@]}"
    echo "$key" > "$cache/ready"
  fi
  lean --version
  exit
fi
test -f "$cache/bridge.json" || { echo 'Run bash scripts/cloud.sh setup first' >&2; exit 2; }
lean --version | grep -F "version $version,"
case ${1:-check} in
  core) shift; core "$@" ;;
  bridge) shift; bridge "$@" ;;
  check|finish)
    core build
    core env lean Audit.lean
    core env leanchecker -v S3xS3
    bridge build
    bridge env leanchecker -v Transport Primitives Continuation MarkedCover SheetAction CuspCoordinates Marking Frames Mobius FourierRoot CuspIntegrals CuspLimits CuspMaximum Nontrivial Normalized CuspGauge BaseCover Periods Regular RegularAtlas Collar CollarVolume NodeCoordinates Nodal NodalBounds NodalTransitions NodalCompact WideLattice WideTorus WideCharts WideRelations WideBounds WideTransitions WideReduction Ends Translation Model CompactModel RadialCharts ModelLifts EndMaps ZeroSection VectorLift PeriodKernel Meridians ThinCycles WideCycle SimplyConnected ModelPoincare EdgeCochain UniversalTwo SmallTriangles Prism RemovableEdges CochainLift CochainFlux RadialPrimitive FibreFlux DiscCylinder CuspCylinder CuspCaps CentralCaps VectorActions LogPaths SmoothSheets PeriodPrimitive LatticeSplitting PeriodErrors OrbitPrimitive CorePrimitive DiscDefect EightDiscs LocalEdges GlueEdges EdgeCharts EdgeTurns NodeEdges CrossBasis CoreBoundary BoundaryMaps ModelHtwo ModelFinite DimensionBound EulerOpen PlaneCuts CoreEuler ShrinkTube EulerTube PeriodCuts EndStrata AxisCharts ThinStrata BroadStrata BroadEuler ModelEuler MiddleSphere InternalNormal FramedTube HandlePair PrimitiveFace LocalDual SurgeryDual SurgeryModel RadialPatch StereoPatch BeltCoordinates AlignedSurgery RegularGerm CompactSlices AmbientGerm BeltFrame TubeGerm TubeLinearization StraightCoordinates EmbeddedBelt SurgeryBelt InverseSurgery
    if [[ ${1:-} == finish ]]; then
      echo '4385fe67650eec53cecafb6d1428cf842945ce95c2273ed76691b9b4d5077874  S3xS3/Statement.lean' | sha256sum -c -
      bridge build Final
      bridge env leanchecker -v Final
      bridge env lean --stdin < scripts/finish.lean.in
    fi ;;
  *) echo 'Expected setup, maintain, core, bridge, check or finish' >&2; exit 2 ;;
esac
