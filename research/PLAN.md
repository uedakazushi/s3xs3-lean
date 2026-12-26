# 研究方針　標準の球面の積の形式化

2026-12-26 / v0.11　[ノート](NOTES.md)・[コードと検証手順](../README.md)・[部分結果の原稿](../papers/s3xs3-lean.tex)

## Cloud Codex の再開点

[検査と起動方法](../CLOUD.md)。`S3xS3.exists_k_trivial : S3xS3.Target` は未証明。[SurgeryModel](../Bridge/SurgeryModel.lean) の `Six.surgery` でモデルから滑らかな単連結整数ホモロジー六次元球面を得た。[InverseSurgery](../Bridge/InverseSurgery.lean) の `Surgery.inverse_surgery` は、この球面と標準球面の微分同相から元のモデルと標準積の微分同相を構成する。各定理はビルドと `leanchecker` 再検査済み。残る入力は手術後の球面の標準性。

```sh
bash scripts/cloud.sh bridge build SphereSixComplex.Prerequisites.Topology.Sphere.Recognition
bash scripts/cloud.sh bridge build SurgeryModel InverseSurgery
```

[上流の判定定理](https://github.com/deancureton/sphere-six-complex/blob/b783b990d46c5f5ce02a4ecbbb2c02408b452cde/SphereSixComplex/Prerequisites/Topology/Sphere/Recognition.lean) `SmoothSixSphere.nonempty_diffeomorph` を Bridge/Final.lean で適用する。結果を逆手術に渡し、`Six.product_of_real`、`Six.exists_six`、`Six.target` と結ぶ。最後に `bash scripts/cloud.sh finish`、[独立に展開した命題との同値](../S3xS3/Comparison.lean) による照合、証明全体の依存公理の監査を行う。

## 固有の目標と判定基準

[reids-fantasy 別稿](https://github.com/uedakazushi/reids-fantasy/blob/main/papers/volume-sphere.tex) §§2–6 の $r=1$ を出発点に、[S3xS3.Target](../S3xS3/Statement.lean) を未証明の仮定なしで閉じる。標準の積への実微分同相が必要。最小 Betti 数だけでは捩れを排除できない。剛性・無限性・接触例はこの目標の範囲外。

## 現状と優先順

- 目標の定義、正則体積形式の座標判定、モデルから標準積への移送を Lean で確認した。上半平面での原始関数、六周回からの周期比、標識付きトーラスの同定は無条件。整数位相の代数部分は指定した行列に対して検証済み。[ノート](NOTES.md) に依存関係と不足する主張を示す。存在定理は未完成。
- Schütt–Top の有理関数を重み付きの二変数被覆に拡張した。二生成元の同時共役を証明し、標識付きの座標、上半平面での平方根と原始関数、24枚の代表行列と射影的安定化群を Lean で得た。種数零の別実装は不要。尖点展開、原始関数の周回、最大値原理から非実周期と上半平面上の族までを構成した。六周回が所定の整数行列で作用すること、底の被覆、商への降下、射影の固有性、正則体積形式と尖点での周期の分離を証明した。
- 穿孔円板上の周期表示を接続し、幅一の五端、幅19の二枚の座標と平滑点の貼り替えまで構成した。閉包による貼り合わせ、Hausdorff 性、コンパクト性、三形式の延長は検証済み。
- 単連結性は普遍被覆への切断を構成して確認した。任意のアーベル群を係数とする辺の方程式を使い、格子の交換子の消滅と八円板での同時整合性から整数第二ホモロジーの消滅を示した。通常部分の凸切断と各層の周期方向の開被覆から Euler 数零を示し、第三ホモロジーの基底二元と連続な球面代表を得た。
- 第一基底元を枠付き三次元球面で表し、手術後の空間の単連結性と整数ホモロジーを証明した。逆手術の同一視は標準球面への微分同相を入力として証明した。上流の六次元球面の判定を接続し、上記の検査を行う。

## 一般原則と保存許可

- 研究全体の入口は [research-hub](https://github.com/uedakazushi/research-hub)。再開時に該当項目、[AGENTS.md](../AGENTS.md) と本方針を確認し、必要な現行資料へ進む。日常の課題とは分ける。
- 数学的重要性、新規性、理解、応用、正確性、実現可能性から目標を見直し、重要な方針変更では理由、達成点、残る課題を現行内容に統合する。履歴は蓄積しない。
- 既知結果と研究成果、証明済み、条件付き、未完成、予想、計算的観察を区別する。主要な仮定・依存・証明箇所・未解決点を明記し、原稿・論理点検・機械計算・形式検証・新規性を別に扱う。誤りは依存先、要約、hub まで訂正する。
- 先行研究の一次資料、参照箇所、書誌と他研究への依存を確認し Introduction で比較する。主たる公表用原稿は日本語 LuaLaTeX の `papers/s3xs3-lean.tex`。hub のテンプレート・組版設定を参照し、論文に十分な証明を保持する。独立稿の役割を方針と README に記す。
- 現行資料だけで再開できるよう、論文外の補題、反例、失敗の理由、着想をノートに統合する。必要なソース、最小の計算資産、依存、再現手順を残す。旧版、日誌、重複、外部 PDF、キャッシュは含めず、有効な成果や再取得不能な資料を失わない。
- GitHub 移行前は日付・版・組版 PDF 付きの現行 bundle を区切りごとに承諾不要で Library に保存し、移行時は内容を検証して main を正本にする。移行済みの本件は通常コミットと main への push を承諾不要で行い、長時間作業では 15〜30 分を目安に保存する。並行変更と公開範囲を守り、force push・Actions 追加や起動は禁止。PDF は原則追跡しない。Library は push 不能時の緊急保存または別途指定時のみ。明示指示なしの既存 Library 資料の削除はしない。
- 日付・版、参照・設定、組版、入力、計算の再現を確認する。先に対象研究の原稿・ノート・方針・README を保存し、実質的変更を最新の research-hub の該当項目に反映する。主要結果の確度、核心、次の一手、依存、再開先、実際の確認日を簡潔に示す。対象と hub は別に成否を確認し、未実施・失敗を報告する。
