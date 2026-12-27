# Cloud Codex から存在定理を検証する

2026-12-27 / v1.0　[方針](research/PLAN.md)・[数学の対応表](research/NOTES.md)・[固定した命題](S3xS3/Statement.lean)

## 環境の設定

[Cloud 環境の公式手順](https://learn.chatgpt.com/docs/environments/cloud-environments) に沿って Work in → Cloud → Create environment から `uedakazushi/s3xs3-lean` の main を選び、Linux x86_64 で準備する。Install script に以下を指定し、セットアップ結果を確認して Publish する。常駐サービスは不要。

```bash
cd "$(git rev-parse --show-toplevel)"
bash scripts/cloud.sh setup
```

実行場所は対象リポジトリ内とする。起動時にチェックアウト先のパスが変わった場合や依存が変わった場合は、リポジトリ直下で `bash scripts/cloud.sh maintain` を実行してパスを更新する。追加取得が必要ならセットアップ側で実施する。環境構築時にこれを指示してもよい。環境の公開と共有範囲の変更は別操作で、共有の変更は不要。

[旧版の環境画面](https://developers.openai.com/codex/cloud/environments/) で二つの欄がある場合は次を使う。

| 設定欄 | コマンド |
| --- | --- |
| Setup script | `bash scripts/cloud.sh setup` |
| Maintenance script | `bash scripts/cloud.sh maintain` |

セットアップには Bash、Python 3.10 以上、curl、GNU tar、zstd、標準のビルドツールを使う。zstd がない場合は apt で導入する。GitHub Releases と codeload、mathlib のキャッシュへの通信が必要。秘密情報は不要。準備済みの範囲ではネットワークなしで検証できる。hub や論文へのアクセスとリモートへの書き込みは別途、環境の権限に従う。

Lean と両方の manifest の固定リビジョンを共有し、Lake のパス指定とビルド成果は .lake 以下に置く。セットアップの PATH は作業段階に継承されないため、以下のラッパーを使う。mathlib の取得範囲は現行の import と使用中の ModularForms から推定する。依存の追加時には必要なら scripts/cloud_deps.py の pending に次の対象を加える。ビルドは作業段階で行う。キャッシュが壊れたら環境のキャッシュを更新してから再セットアップする。

## 再検証を依頼する場合

> AGENTS.md と research/PLAN.md に従い、固定した標準積上の `S3xS3.exists_k_trivial` を再検証して下さい。`bash scripts/cloud.sh finish` の成功と `python3 -B scripts/audit-final.py` による独立照合をともに確認し、定理の型と依存公理を報告して下さい。

新しいタスクでは最新の保存済みブランチを使う。差分しか返せない環境では、未反映の差分を失わないよう同じタスクで続行する。別のタスクを main から開始する前に main への反映を確認する。自動で別タスクを発行する仕組みはない。

## 作業と検査

| 用途 | リポジトリ直下から実行 |
| --- | --- |
| 本体の一部 | `bash scripts/cloud.sh core build S3xS3.Decagon.Belyi` |
| 外部依存を含む部分 | `bash scripts/cloud.sh bridge build Nontrivial` |
| 一意化の上流定理 | `bash scripts/cloud.sh bridge build SphereSixComplex.Prerequisites.Periods.Uniformization.ModularJ.ModularForms` |
| 上流の型と公理 | `bash scripts/cloud.sh bridge env lean --stdin < scripts/modular-j.lean.in` |
| 既存部分のビルド・公理表示・再検査 | `bash scripts/cloud.sh check` |
| 六次元球面の判定 | `bash scripts/cloud.sh bridge build SphereSixComplex.Prerequisites.Topology.Sphere.Recognition` |
| 存在定理のビルド | `bash scripts/cloud.sh bridge build Final` |
| 全体の最終判定 | `bash scripts/cloud.sh finish` |
| 独立照合と両証明の依存監査 | `python3 -B scripts/audit-final.py` |
| 独立照合だけを再実行 | `bash scripts/cloud.sh bridge env lean --stdin < scripts/independent.lean.in` |
| 同値証明とその依存を空の環境から検査 | `bash scripts/cloud.sh core env leanchecker --fresh -v S3xS3.Comparison` |
| 問題文と証明を別々に書き出して照合する追加検査 | `bash scripts/check-export.sh` |
| `Final` とその依存先の[標準カーネルでの分割検査](scripts/check-staged.sh) | `bash scripts/check-staged.sh` |

既定は LEAN_NUM_THREADS=1。メモリに余裕があるときだけ並列度を上げる。全検査と他の Lean プロセスを並走させない。上流の全解答を一括でビルドしない。check の公理表示は目視で確認する。新しいモジュールは集約 import または Bridge の対象と replay リストに加える。

[Bridge/Final.lean](Bridge/Final.lean) を Lean ライブラリ `Final` として登録した。通常の `check` は本体と Bridge の補題群を再検査する。`finish` はこれに加え、[Statement.lean](S3xS3/Statement.lean) の SHA-256、`Final` のビルドと再検査、[定理の型と依存公理](scripts/finish.lean.in) を検査する。型は引数のない `S3xS3.Target` そのもの、許す公理は `propext`、`Classical.choice`、`Quot.sound` に限る。

## 独立照合と依存監査

[Independent](S3xS3/Independent.lean) は mathlib のみを import し、単位球面の積、複素モデル、恒等写像の両方向の滑らかさ、各点で非零の複素交代三形式と通常のチャート上の局所解析性を記述する。[Comparison](S3xS3/Comparison.lean) はこの命題と固定命題の同値を証明する。いずれもモデル構成を import しない。

[独立照合](scripts/independent.lean.in) では定理をこの同値に渡し、上流の `Challenge` と `Solution` が import されていないことも調べる。[依存監査](scripts/audit-final.py) は問題文と最終検査ファイルの SHA-256 を照合し、上流の [検査器](https://github.com/deancureton/sphere-six-complex/tree/b783b990d46c5f5ce02a4ecbbb2c02408b452cde/scripts) を再利用する。ソースの検査で表示される二つのプレースホルダーは上流の `Challenge.lean` だけにある。実際の証明依存は、`AxiomAudit.lean` の import と探索の起点だけを差し替えて、最終定理と独立命題の証明からたどる。型・証明項・帰納型・構成子・再帰子規則を調べる。

## 書き出した証明による追加の照合

`finish` の後に `bash scripts/check-export.sh` を実行できる。作業用の `.lake/check-export/` に問題文と証明のデータを別々に作る。今回の書き出しは合計約 2.6 GiB。これらのファイルは Git で追跡しない。

1. [check-export.sh](scripts/check-export.sh) は SHA-256 を確認した `Statement.lean` を別ディレクトリで元のモジュール名のままコンパイルする。構成を読み込まないこの環境と `Final` の環境から、それぞれ `S3xS3.Target` と `S3xS3.exists_k_trivial` を依存先ごと `leanexport` で書き出す。両方に固定版 [Lake の検査対象](https://github.com/leanprover/lean4/blob/470d5ce1400764999581fd26d5d72b00d990b0f4/src/lake/Lake/CLI/Check.lean) のカーネル組み込み定数と許可公理を含める。
2. [compare-export.lean.in](scripts/compare-export.lean.in) はどちらの開発も import せず、二つのファイルを読む。問題文が閉じた命題、最終宣言がその命題を型とする定理であることを確認する。`Lake.Check.compareAt` に問題文側の全宣言を固定した比較対象として渡す。差し替えを許す定理名と定義名の配列はともに空である。従って `Target` の定義の本体とその依存先も比較される。`Lake.Check.checkAxioms` で証明の依存公理も検査する。
3. 同じ証明データを、固定版ツールチェーンに付属する [lean4lean](https://github.com/Kha/lean4lean/blob/lean4-bundle-4.35/Main.lean) の `--import` で空の環境から検査する。比較には Lake の関数を直接用いており、`lake comparator` のサンドボックスや全検証器の実行はこの手順に含まない。

上流の検査器で数えるのは独立命題を含む二つの証明から到達する宣言である。書き出した宣言の数には組み込み定数や帰納型に付随する宣言も入る。書き出しの起点となる定理は `S3xS3.exists_k_trivial` 一つである。今回の書き出しは167,415宣言。`lean4lean` は定義30,687、定理131,267、不透明定数64、公理3、帰納型のブロック1,748、商の宣言1の合計163,770件を検査した。構成子と再帰子は帰納型の検査に含む。

同じデータに対する `bash scripts/cloud.sh core env leanchecker --from-export .lake/check-export/proof.jsonl` と、`Final` の依存全体をまとめて読む `bash scripts/cloud.sh bridge env leanchecker --fresh -v Final` は、16 GiB の環境ではメモリ上限で停止した。`finish` の各モジュールの `leanchecker` と、書き出したデータに対する `lean4lean` はこの環境で成功した。

## 標準カーネルでの分割検査

`finish` の後に `bash scripts/check-staged.sh` を実行できる。対象は `Final` とその import 先全体であり、上で書き出したファイルは使わない。標準の [Lean.Replay](https://github.com/leanprover/lean4/blob/470d5ce1400764999581fd26d5d72b00d990b0f4/src/Lean/Replay.lean) を各区間に使う。

一括検査では上流の `CliffordBoundaryBott.exists_connecting_sphere` と `QuaternionCommutatorNativeSphere.degreeMap_pointed_surjective` に多くの時間とメモリを要した。元の公開範囲で同じ証明項を渡すと、各ファイルの全宣言の検査と照合は読み込み後に数秒で終わった。このため、次の二つのモジュールで区切る。

- [CliffordBoundarySpinorLift](https://github.com/deancureton/lean-proofs/blob/613af5fc94f43562c18d4e9ae8936beebaaf1b29/Wikipedia/HomotopyGroupsOfSpheres/CliffordBoundarySpinorLift.lean) は1宣言を追加する。親の `CliffordBoundarySpinorFiber` とその依存先は最初に `leanchecker --fresh` で空の環境から再検査する。
- [QuaternionCommutatorNativePrimitivity](https://github.com/deancureton/lean-proofs/blob/613af5fc94f43562c18d4e9ae8936beebaaf1b29/Wikipedia/NoExoticSixSphere/QuaternionCommutatorNativePrimitivity.lean) は8宣言を追加する。親の環境に至るまでの追加分も先に再検査する。

[staged-replay.lean.in](scripts/staged-replay.lean.in) は二つのモジュールで、元の import 範囲で読んだ宣言（順に380,444件と435,962件）を非公開の本体を含む環境と照合する。Lean が[本体を非公開にした場合](https://github.com/leanprover/lean4/blob/470d5ce1400764999581fd26d5d72b00d990b0f4/src/Lean/AddDecl.lean)は名前・型・宇宙パラメータと安全性の対応を調べる。当該モジュールの宣言は非公開部分にある元の証明項のまま `Kernel.Environment.replay` に渡す。追加した定理や定義を検査後の環境と本体ごと照合する。

二つの間と二つ目から `Final` までの区間は非公開部分を含む環境同士の差分を取り、同じ `replay` で検査する。同名同型の自動生成定理の証明項が異なる場合は別の証明項も `Kernel.check` と `Kernel.isDefEq` で検査する。最後に定理の型を確認する。

この環境で分割検査に成功した。対象は `Final` を含む13,851モジュール、645,394宣言。各区間で加わる名前は順に491,946件、1件、60,590件、8件、92,849件である。`leanchecker` と同じく、`replay` は `unsafe` と `partial` を対象外とし、構成子と再帰子はカーネルが生成するものと比較する。このため、二つの区間で追加した60,590件と92,849件のうち、照合対象はそれぞれ60,560件と92,783件となった。独立照合ではさらに `S3xS3.Independent` と `S3xS3.Comparison` を読み込む。

## Linux のメモリマッピング上限

この固定版の Lean は非公開宣言まで含む import で、一モジュールにつき最大五つのファイルをマップする。上限 `vm.max_map_count=65530` の環境では、`Final` の検査中に `mmap` が失敗し、存在する `.olean.private` の読み取りエラーになることがある。

上限が 80000 未満の Linux では、Bridge の `leanchecker` で最後の対象が `Final` の場合、`lean --stdin` の場合、上の追加検査で `Final` を書き出す場合と分割検査で `lean --run` を呼ぶ場合に、[lean_oleans.py](scripts/lean_oleans.py) が `Wikipedia` の元の `.olean`、`.olean.server`、`.olean.private` 全てに一時リンクを作る。Lean の [Environment.lean](https://github.com/leanprover/lean4/blob/470d5ce1400764999581fd26d5d72b00d990b0f4/src/Lean/Environment.lean) の `readIRPartsOfMod` が許すとおり、同ライブラリの実行コード用の `.ir.sig` と `.ir` をこの検索先に置かない。カーネルの全宣言と非公開の証明項は元のファイルから読む。検査の引数、標準入力、終了コードをそのまま渡す。ビルド時は Lake の通常のパスを使う。システム設定の変更は不要。
