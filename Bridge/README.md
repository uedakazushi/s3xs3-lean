# 正則体積形式の標準積への移送

2026-12-27 / v1.0

[研究方針](../research/PLAN.md)・[目標命題](../S3xS3/Statement.lean)・[移送](Transport.lean)・[存在定理](Final.lean)

`S3xS3.target_of_diffeomorph` は、複素三次元多様体 $X$ と正則標準束の自明性、実微分同相 $X\to S^3\times S^3$ を入力として、固定した積上の `S3xS3.Target` を得る条件付き補題。`S3xS3.target_iff_exists_model` により、この入力の存在と目標が同値である。[CompactModel](CompactModel.lean) で $X$ と三形式を構成し、[SimplyConnected](SimplyConnected.lean) で単連結性を示した。[Final](Final.lean) で実微分同相も構成し、追加仮定なしで `S3xS3.exists_k_trivial : S3xS3.Target` を証明した。

- 逆微分による三形式の引き戻しを定義し、全射性で非消滅を、連鎖律で逆チャートに沿う係数の一致を示す。
- [AtlasTransport](https://github.com/deancureton/sphere-six-complex/blob/b783b990d46c5f5ce02a4ecbbb2c02408b452cde/ForMathlib/Geometry/Manifold/AtlasTransport.lean) の `transportChartedSpace`、`isManifold_transportChartedSpace`、`transportDiffeomorph` を使う。移したチャートの像は元のチャートの像と等しい。
- [RestrictScalars](https://github.com/deancureton/sphere-six-complex/blob/b783b990d46c5f5ce02a4ecbbb2c02408b452cde/ForMathlib/Geometry/Manifold/RestrictScalars.lean) の `isManifoldRealOfComplex` で同じアトラスを実数体上に制限し、微分同相を合成して恒等写像の両向きの滑らかさを得る。

上流は [Apache 2.0](https://github.com/deancureton/sphere-six-complex/blob/b783b990d46c5f5ce02a4ecbbb2c02408b452cde/LICENSE)。移送には上記二モジュールを依存として読み込む。上流の六次元球面の最終解答には依存しない。ホモロジーの定義の依存先には上流の ChallengeDefs が含まれる。この追加の依存はリポジトリ直下のビルドから独立している。

`target_iff_atlas` はさらに座標関数の条件まで展開する。[Continuation](Continuation.lean) は局所の重さ三の式と共通極限を入力に、原始関数の周回・六周回の閉性を示し、非自明性の仮定の下で標識付きの族を得る。

[MarkedCover](MarkedCover.lean) 以下では、正規化モジュラー関数の一意化と mathlib の Ramanujan の微分公式から六値を避ける有理型座標を作る。[Frames](Frames.lean) の `Marking.parameter` は六つの周回に対応する尖点の局所表示を与える。[FourierRoot](FourierRoot.lean) で正則平方根の符号を定め、[CuspLimits](CuspLimits.lean) で `Cusp` の入力を構成した。[Nontrivial](Nontrivial.lean) の `exists_marked_family` は非自明性を証明して、標識付き上半平面上の族を与える。

被覆の延長は [ModelLifts](ModelLifts.lean) で TauCeti の普遍被覆を利用する。[ModelPoincare](ModelPoincare.lean) で上流の第一 Hurewicz 定理と整数 Poincaré 双対性を適用し、次数 0, 1, 5, 6 の整数ホモロジーを決定した。[ModelHtwo](ModelHtwo.lean) は通常部分での原始コチェインを八円板に合わせ、小さい三角形への延長から整数の次数 2, 4 の消滅と次数 3 の捩れなしを導く。

[ModelFinite](ModelFinite.lean) は [lean-proofs のコンパクト Morse 理論](https://github.com/deancureton/lean-proofs/blob/613af5fc94f43562c18d4e9ae8936beebaaf1b29/Wikipedia/HopfProblem/DegreeCollapseCompactHomologyFinite.lean) から有限生成性を得る。[DimensionBound](DimensionBound.lean) では [differential-geometry のコンパクト台の計算](https://github.com/deancureton/differential-geometry/blob/67e3631e3b8f532a31ac2375b2d50a4369044eec/DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ManifoldCompactHomology.lean) をモデルとその各開集合に適用した。次数 3 は有限生成自由である。

[CoreEuler](CoreEuler.lean) では通常部分を凸開集合上で自明化した。[PeriodCuts](PeriodCuts.lean) では格子で割られる層を加えたときの変化を、各周期座標に沿う二つの開弧で計算する。[ThinStrata](ThinStrata.lean) と [BroadEuler](BroadEuler.lean) で節点も含めてこの計算を適用した。[ModelEuler](ModelEuler.lean) の `homology_volume_model` は単連結なコンパクト複素三次元多様体、正則体積形式と全次数の整数ホモロジーを与える。第三ホモロジーは自由で階数 2。[MiddleSphere](MiddleSphere.lean) では [lean-proofs の球面代表](https://github.com/deancureton/lean-proofs/blob/613af5fc94f43562c18d4e9ae8936beebaaf1b29/Wikipedia/NoExoticSixSphere/IntegralSphereHomotopyClass.lean) を用いて基底元を連続写像で実現した。[InternalNormal](InternalNormal.lean) はコンパクトな多様体の管状レトラクションを取り、与えられた埋め込みの接空間への射影を用いて三次元球面上の内部法枠を構成する。

[PrimitiveFace](PrimitiveFace.lean) では原始類の枠付き埋め込みを構成した。[HandlePair](HandlePair.lean) は共通のハンドル体の二つの完全列を使う。[LocalDual](LocalDual.lean) は上流の鎖複体の分裂と Kronecker 写像の単射性を結ぶ。[SurgeryDual](SurgeryDual.lean) と [SurgeryModel](SurgeryModel.lean) で手術後の滑らかな単連結整数ホモロジー六次元球面を得た。

[InverseSurgery](InverseSurgery.lean) の `Surgery.inverse_surgery` は手術後の多様体と標準球面の微分同相を入力に、手術前の多様体と標準積の微分同相を得る。[lean-proofs の二次元球面のイソトピー](https://github.com/deancureton/lean-proofs/blob/613af5fc94f43562c18d4e9ae8936beebaaf1b29/Wikipedia/HopfProblem/DegreeCollapseTwoSphereHomotopyIsotopy.lean) を使い、[StraightCoordinates](StraightCoordinates.lean) でベルト近傍の座標を揃えて [AlignedSurgery](AlignedSurgery.lean) で補集合の写像を延長する。実座標には上流の `SphereSixComplex.complexToRealModel` を使う。

[Final](Final.lean) の `Six.product_diffeomorph` は `Six.surgery` の返すアトラス、単連結性と整数ホモロジーを [SmoothSixSphere.nonempty_diffeomorph](https://github.com/deancureton/sphere-six-complex/blob/b783b990d46c5f5ce02a4ecbbb2c02408b452cde/SphereSixComplex/Prerequisites/Topology/Sphere/Recognition.lean) に渡す。この定理は $h$ コボルディズム定理による同相と [noExoticSixSpheres](https://github.com/deancureton/lean-proofs/blob/613af5fc94f43562c18d4e9ae8936beebaaf1b29/Wikipedia/NoExoticSixSphere/Classification.lean) を用い、手術で得た滑らかな構造に対して微分同相を与える。逆手術の後に `Six.product_of_real` で実座標を戻す。`Six.exists_six` のモデルにこれを適用し、`Six.target` で標準積に移す。

## 検証手順

リポジトリ直下で以下を行う。初回のセットアップには GitHub と mathlib キャッシュへの接続が必要。準備済みの環境では取得済みの固定版を再利用する。

```sh
bash scripts/cloud.sh setup  # 初回
bash scripts/cloud.sh bridge build Final
bash scripts/cloud.sh bridge env leanchecker -v Final
bash scripts/cloud.sh finish
python3 -B scripts/audit-final.py
```

全体の手順と Linux のファイルマッピング上限への対応は [CLOUD.md](../CLOUD.md) を参照。独立照合には [mathlib だけで記述した命題](../S3xS3/Independent.lean) と [固定命題との同値](../S3xS3/Comparison.lean) を使う。

上流の manifest から依存版を固定し、相対依存 VanKampen のパスを新しい作業場所に合わせた。直下で共有する 9 依存のリビジョン一致を検査済み。固定版のローカル取得物を Lake の `--packages` で指定してビルドを確認した。上記の主要定理の `#print axioms` は `propext`、`Classical.choice`、`Quot.sound` のみ。今回は準備済みの依存とキャッシュを再利用した。

[Primitives](Primitives.lean) では上流の `ForMathlib.Analysis.Complex.UpperHalfPlane.Cayley` と `ForMathlib.Analysis.Complex.AnalyticSquareRoot` を使用する。mathlib の円板の原始関数定理を上半平面へ移し、指定した座標から正則平方根・二段の原始関数を得る。標識と各補題の仮定の対応は[ノート](../research/NOTES.md)に記す。
