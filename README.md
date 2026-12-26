# 標準の三次元球面の積と正則体積形式

2026-12-27 / v0.12　最終検査中

[Cloud Codex での環境設定・開始文・検証](CLOUD.md)　通常の検証は `bash scripts/cloud.sh check`、無条件の存在定理の最終判定は `bash scripts/cloud.sh finish`。先に環境のセットアップを行う。

[研究方針](research/PLAN.md) · [数学と実装の対応](research/NOTES.md) · [部分結果の原稿](papers/s3xs3-lean.tex) · [目標命題](S3xS3/Statement.lean) · [六次元球面プロジェクトの利用](Bridge/README.md)

標準の滑らかな $S^3\times S^3$ に、至る所消えない正則三形式をもつ複素構造が存在する、という [reids-fantasy 別稿](https://github.com/uedakazushi/reids-fantasy/blob/main/papers/volume-sphere.tex) 定理 1.1 の存在部分を Lean 4 で証明する。原論文は同リポジトリ、形式化と十角形による短縮案はこちらを正本とする。[Final](Bridge/Final.lean) で **`S3xS3.exists_k_trivial : S3xS3.Target`** を追加の仮定なしで証明し、個別にビルド・再検査した。全検査と独立照合は[研究方針](research/PLAN.md)参照。

| 検証した部分 | ソース |
| --- | --- |
| ヤコビアンによる座標の変換則と接空間上の正則体積形式の同値 | [Volume](S3xS3/Volume.lean) |
| Schütt–Top の多項式から得られる24枚の被覆 | [Belyi](S3xS3/Decagon/Belyi.lean)・[Cover](S3xS3/Decagon/Cover.lean)・[Scaled](S3xS3/Decagon/Scaled.lean) |
| 十角形と二生成元の同時共役 | [Dessin](S3xS3/Decagon/Dessin.lean)・[Rigidity](S3xS3/Decagon/Rigidity.lean) |
| 上半平面の座標とその微分、シートへの推移的な作用 | [MarkedCover](Bridge/MarkedCover.lean)・[SheetAction](Bridge/SheetAction.lean) |
| 六端の標識付き正則座標、代表行列、射影的安定化群 | [CuspCoordinates](Bridge/CuspCoordinates.lean)・[Marking](Bridge/Marking.lean)・[Frames](Bridge/Frames.lean) |
| 正則値と節点の局所座標での体積係数 | [Jacobian](S3xS3/Decagon/Jacobian.lean) |
| 六周回の閉性と非自明性から周期比の非実性 | [Period](S3xS3/Decagon/Period.lean) |
| 周期格子の変換、商ファイバーの標識付き同相 | [Torus](S3xS3/Decagon/Torus.lean) |
| 変動する格子による商と局所自明化、射影の固有性 | [Family](S3xS3/Decagon/Family.lean) |
| 指定した整数局所系の境界写像・巡回路の分解、外積の関係 | [Integral](S3xS3/Decagon/Integral.lean)・[Exterior](S3xS3/Decagon/Exterior.lean) |
| 正則平方根の尖点での一次消滅と重さ三の変換則 | [Mobius](Bridge/Mobius.lean)・[FourierRoot](Bridge/FourierRoot.lean) |
| 原始関数の展開、共通極限、六周回の閉性 | [CuspIntegrals](Bridge/CuspIntegrals.lean)・[CuspLimits](Bridge/CuspLimits.lean)・[Continuation](Bridge/Continuation.lean) |
| 最大値原理による周期の非自明性、標識付き上半平面上のトーラス族の存在 | [CuspMaximum](Bridge/CuspMaximum.lean)・[Nontrivial](Bridge/Nontrivial.lean) |
| 標識付き座標の平方根と原始関数（入力の存在は MarkedCover で証明） | [Primitives](Bridge/Primitives.lean) |
| 周期の整数拡大と六端での格子・体積係数の分離 | [Normalized](Bridge/Normalized.lean)・[CuspGauge](Bridge/CuspGauge.lean)・[Periods](Bridge/Periods.lean) |
| 楕円点を含む底の被覆、トーラス族の商と固有性 | [BaseCover](Bridge/BaseCover.lean)・[Regular](Bridge/Regular.lean) |
| 局所同相写像からのアトラスと正則部分の正則体積形式 | [Presentation](S3xS3/Presentation.lean)・[RegularAtlas](Bridge/RegularAtlas.lean) |
| 稠密開集合上の関係の閉包によるアトラスと体積形式 | [ChartChange](S3xS3/ChartChange.lean)・[Patch](S3xS3/Patch.lean)・[Gluing](S3xS3/Gluing.lean) |
| 穿孔円板上の周期表示と三形式、幅一の五つの充填 | [Collar](Bridge/Collar.lean)・[CollarVolume](Bridge/CollarVolume.lean)・[NodalTransitions](Bridge/NodalTransitions.lean)・[NodalCompact](Bridge/NodalCompact.lean) |
| 幅19の巡回商と二枚の座標、重なりとコンパクトな代表 | [WideLattice](Bridge/WideLattice.lean)・[WideCharts](Bridge/WideCharts.lean)・[WideTransitions](Bridge/WideTransitions.lean)・[WideReduction](Bridge/WideReduction.lean) |
| 六端の充填と平滑点の貼り替え、コンパクトな複素三次元モデルと正則体積形式 | [Ends](Bridge/Ends.lean)・[Translation](Bridge/Translation.lean)・[Model](Bridge/Model.lean)・[CompactModel](Bridge/CompactModel.lean) |
| 被覆の切断の延長、普遍被覆への持ち上げ | [Lifts](S3xS3/Lifts.lean)・[RadialCharts](Bridge/RadialCharts.lean)・[ModelLifts](Bridge/ModelLifts.lean) |
| 零切断の延長とベクトル空間への持ち上げ、消える周期の部分群 | [EndMaps](Bridge/EndMaps.lean)・[ZeroSection](Bridge/ZeroSection.lean)・[VectorLift](Bridge/VectorLift.lean)・[PeriodKernel](Bridge/PeriodKernel.lean) |
| 閉路の比較、幅一・幅19・平滑点での全周期の消滅、モデルの単連結性 | [Meridians](Bridge/Meridians.lean)・[ThinCycles](Bridge/ThinCycles.lean)・[WideCycle](Bridge/WideCycle.lean)・[SimplyConnected](Bridge/SimplyConnected.lean) |
| 普遍二次コサイクルと小さい鎖の判定、ホモトピーによる移送 | [UniversalTwo](Bridge/UniversalTwo.lean)・[SmallTriangles](Bridge/SmallTriangles.lean)・[Prism](Bridge/Prism.lean) |
| ファイバーの交換子と横断円板、格子の持ち上げ | [Alternating](S3xS3/Decagon/Alternating.lean)・[CuspCaps](Bridge/CuspCaps.lean)・[CentralCaps](Bridge/CentralCaps.lean)・[PeriodPrimitive](Bridge/PeriodPrimitive.lean)・[LatticeSplitting](Bridge/LatticeSplitting.lean) |
| 周回の補正、商への降下、八円板での同時整合性 | [DualCycles](S3xS3/Decagon/DualCycles.lean)・[PeriodErrors](Bridge/PeriodErrors.lean)・[CorePrimitive](Bridge/CorePrimitive.lean)・[EightDiscs](Bridge/EightDiscs.lean) |
| 平滑端と節点での局所解、頂点補正による貼り合わせ | [EdgeTurns](Bridge/EdgeTurns.lean)・[NodeEdges](Bridge/NodeEdges.lean)・[BoundaryMaps](Bridge/BoundaryMaps.lean)・[GlueEdges](Bridge/GlueEdges.lean) |
| 整数第二ホモロジーの消滅、双対性、第三ホモロジーの有限生成性と自由性、次元評価 | [ModelHtwo](Bridge/ModelHtwo.lean)・[ModelPoincare](Bridge/ModelPoincare.lean)・[ModelFinite](Bridge/ModelFinite.lean)・[DimensionBound](Bridge/DimensionBound.lean) |
| 有限開被覆による加法性、底の凸切断、通常部分の Euler 数零 | [EulerOpen](Bridge/EulerOpen.lean)・[PlaneCuts](Bridge/PlaneCuts.lean)・[CoreEuler](Bridge/CoreEuler.lean) |
| 管状近傍の連続な半径、周期方向の開弧と重なりの計算 | [ShrinkTube](Bridge/ShrinkTube.lean)・[EulerTube](Bridge/EulerTube.lean)・[PeriodCuts](Bridge/PeriodCuts.lean) |
| 七端の分離と周期格子、全体の Euler 数零、整数の第三ホモロジーの基底二元 | [EndStrata](Bridge/EndStrata.lean)・[AxisCharts](Bridge/AxisCharts.lean)・[ThinStrata](Bridge/ThinStrata.lean)・[BroadStrata](Bridge/BroadStrata.lean)・[BroadEuler](Bridge/BroadEuler.lean)・[ModelEuler](Bridge/ModelEuler.lean) |
| 第二ホモトピー群の消滅、第三 Hurewicz 同型と原始三次類の連続な球面代表 | [MiddleSphere](Bridge/MiddleSphere.lean) |
| コンパクト六次元多様体の管状レトラクション、埋め込まれた三次元球面の法枠 | [InternalNormal](Bridge/InternalNormal.lean) |
| 原始三次類の枠付き埋め込みと手術用の閉円板座標 | [FramedTube](Bridge/FramedTube.lean)・[PrimitiveFace](Bridge/PrimitiveFace.lean) |
| 共通のハンドル体と手術後の単連結な整数ホモロジー六次元球面 | [HandlePair](Bridge/HandlePair.lean)・[LocalDual](Bridge/LocalDual.lean)・[SurgeryDual](Bridge/SurgeryDual.lean)・[SurgeryModel](Bridge/SurgeryModel.lean) |
| ベルトの補集合と芯での座標、両方向の滑らかな延長 | [RadialPatch](Bridge/RadialPatch.lean)・[StereoPatch](Bridge/StereoPatch.lean)・[BeltCoordinates](Bridge/BeltCoordinates.lean)・[AlignedSurgery](Bridge/AlignedSurgery.lean) |
| コンパクト集合に沿う局所微分同相の変形 | [RegularGerm](Bridge/RegularGerm.lean)・[CompactSlices](Bridge/CompactSlices.lean)・[AmbientGerm](Bridge/AmbientGerm.lean) |
| 管状座標の線形化と法枠の調整、一様な半径 | [BeltFrame](Bridge/BeltFrame.lean)・[TubeGerm](Bridge/TubeGerm.lean)・[TubeLinearization](Bridge/TubeLinearization.lean)・[StraightCoordinates](Bridge/StraightCoordinates.lean) |
| ベルトの同一視、手術後が標準球面であるという仮定の下での逆手術 | [EmbeddedBelt](Bridge/EmbeddedBelt.lean)・[SurgeryBelt](Bridge/SurgeryBelt.lean)・[InverseSurgery](Bridge/InverseSurgery.lean) |
| 通常のチャートでの解析性と恒等写像の双方向の滑らかさによる独立命題、固定命題との同値 | [Independent](S3xS3/Independent.lean)・[Comparison](S3xS3/Comparison.lean) |
| 正則体積形式をもつモデルと実微分同相から標準積への移送 | [Transport](Bridge/Transport.lean) |
| 手術後の球面の判定、標準積への微分同相、固定した存在命題 | [Final](Bridge/Final.lean) |

## 再現

Lean `v4.35.0-rc3`。直下は mathlib だけに依存し、[Bridge](Bridge/) でのみ [sphere-six-complex](https://github.com/deancureton/sphere-six-complex) を読み込む。両方の manifest を固定した。elan と Git が必要。

```sh
bash scripts/cloud.sh setup  # 初回
bash scripts/cloud.sh check
```

[Audit.lean](Audit.lean) は目標の展開と主要補題の依存公理を表示する。Bridge はビルド時に表示する。今回の検証は GitHub の固定コミットのソースを別途展開し、Lake の `--packages` でローカルパスを指定、必要な mathlib のキャッシュを取得して実行した。通常の Git による一括取得は未検証。Python 3 と SymPy による独立計算は `python3 scripts/volume_decagon.py`。Lean は出力ファイルや外部計算オラクルに依存しない。

三形式は [Left to Solve, MO 438252](https://github.com/lefttosolve2/open-math-agents/blob/b3ed6a6c34e79948845d7f88a96a6ab699121aec/statements/mo-438252.lean) の定義を改変して使用した。原著者・変更点はソース冒頭、該当部分の利用条件は [Apache 2.0](third_party/Apache-2.0.txt) を参照。

2026-12-26 にコンパクト化までの `bash scripts/cloud.sh check` が成功した。その後、InverseSurgery と Comparison までの追加84モジュールも個別にビルドし `leanchecker` で再検査した。合計140モジュール、依存公理を表示した510宣言で現れたのは `propext`、`Classical.choice`、`Quot.sound` の部分集合のみ。再検査は import した環境を用いる。全外部ライブラリを空の環境から再検証するものではない。

日本語草稿は直下で `latexmk papers/s3xs3-lean.tex` を実行する。LuaLaTeX、LuaTeX-ja と latexmk が必要。PDF と SyncTeX は `build/` に出力する。VS Code ではリポジトリ全体を開き LaTeX Workshop を使う。今回の確認は設定の点検とレシピ相当のコマンドによる組版までで、VS Code の UI は未操作。
