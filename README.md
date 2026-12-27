# 標準の三次元球面の積と正則体積形式

2026-12-27 / v1.0

[研究方針](research/PLAN.md) · [数学と実装の対応](research/NOTES.md) · [原稿](papers/s3xs3-lean.tex) · [固定した目標](S3xS3/Statement.lean) · [六次元球面プロジェクトの利用](Bridge/README.md) · [検証手順](CLOUD.md)

標準の滑らかな $S^3\times S^3$ 上に、至る所消えない正則三形式をもつ複素構造が存在する。[Final](Bridge/Final.lean) の **`S3xS3.exists_k_trivial : S3xS3.Target`** はこれを追加の仮定なしで証明する。

これは [reids-fantasy 別稿](https://github.com/uedakazushi/reids-fantasy/blob/8c8b1285f1046e4146375f15c01bd2580d4c96d4/papers/volume-sphere.tex) 定理 1.1 の存在部分に当たる。原論文は同リポジトリ、十角形を使う別証と Lean 形式化はこちらを正本とする。原始三次類に沿う手術と既存の六次元球面の判定定理、逆手術から標準積への実微分同相を構成した。

[独立命題](S3xS3/Independent.lean) は二つの単位球面の積上で、恒等写像の両方向の滑らかさと通常のチャートでの三形式の解析性を直接要求する。目標や構成を読み込まずに記述し、[固定命題との同値](S3xS3/Comparison.lean) を Lean で証明した。検証結果とコマンドは[再現](#再現)にまとめた。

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

Lean `v4.35.0-rc3`。直下は mathlib だけに依存し、[Bridge](Bridge/) で [sphere-six-complex](https://github.com/deancureton/sphere-six-complex/tree/b783b990d46c5f5ce02a4ecbbb2c02408b452cde) を読み込む。二つの Lake manifest で依存を固定した。[環境の準備](CLOUD.md) に従い、リポジトリ直下で順に実行する。

```sh
bash scripts/cloud.sh setup    # 初回。準備済みでパスが変わった場合は maintain
bash scripts/cloud.sh finish
python3 -B scripts/audit-final.py
```

`finish` は本体23モジュールと Bridge の118モジュールをビルドし、計141モジュールを `leanchecker` で再検査した。[Audit](Audit.lean) と Bridge の `#print axioms` で確認した512宣言の依存公理はすべて許容範囲内だった。問題文の SHA-256 と [最終検査](scripts/finish.lean.in) の照合に合格し、定理の型は引数のない `S3xS3.Target`、依存公理は `propext`、`Classical.choice`、`Quot.sound` の三つだった。

[独立照合](scripts/independent.lean.in) では上の同値を適用して独立命題を証明した。[監査](scripts/audit-final.py) は両証明から到達する 166,021 宣言をたどり、同じ三公理だけを確認した。読み込まれた13,853モジュールに上流の問題文 `Challenge` と全解答 `Solution` は含まれない。同値証明は `leanchecker --fresh -v S3xS3.Comparison` で mathlib の依存を含め空の環境からも再検査した。

[証明データの追加照合](scripts/check-export.sh) では固定した `Statement.lean` を別にコンパイルした。`Lake.Check.compareAt` により、`S3xS3.Target` の定義の本体を含む問題文側の35,760宣言が証明側とすべて一致した。証明側の書き出しは167,415宣言。別実装のカーネル `lean4lean` で空の環境からの検査にも成功した。対象の数え方と一括検査のメモリ制限は [追加検査の手順](CLOUD.md#書き出した証明による追加の照合) を参照。

[標準カーネルでの分割検査](CLOUD.md#標準カーネルでの分割検査) で `Final` を含む13,851モジュールを再検査した。上流の二つのモジュールは元の公開範囲で検査し、どの区間でも非公開の証明項を含む元の宣言を用いた。

今回は固定コミットのソースと mathlib のキャッシュを再利用し、Lake の `--packages` でローカルパスを指定した。Linux のマッピング数上限への対処は [CLOUD.md](CLOUD.md#linux-のメモリマッピング上限) を参照。Python 3 と SymPy による整数計算の検算は `python3 scripts/volume_decagon.py`。Lean の証明はこの出力に依存しない。

三形式は [Left to Solve, MO 438252](https://github.com/lefttosolve2/open-math-agents/blob/b3ed6a6c34e79948845d7f88a96a6ab699121aec/statements/mo-438252.lean) の定義を改変して使用した。原著者・変更点はソース冒頭、該当部分の利用条件は [Apache 2.0](third_party/Apache-2.0.txt) を参照。

日本語草稿は直下で `latexmk papers/s3xs3-lean.tex` を実行する。LuaLaTeX、LuaTeX-ja と latexmk が必要。PDF と SyncTeX は `build/` に出力する。VS Code ではリポジトリ全体を開き LaTeX Workshop を使う。今回の確認は設定の点検、レシピ相当のコマンドによる組版と SyncTeX の両方向の照合までで、VS Code の UI は未操作。
