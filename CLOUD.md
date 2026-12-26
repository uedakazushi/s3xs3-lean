# Cloud Codex から存在定理を証明する

2026-12-26 / v0.2　[方針](research/PLAN.md)・[数学の対応表](research/NOTES.md)・[固定した命題](S3xS3/Statement.lean)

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

Lean と両方の manifest の固定リビジョンを共有し、Lake のパス指定とビルド成果は .lake 以下に置く。セットアップの PATH は作業段階に継承されないため、以下のラッパーを使う。mathlib の取得範囲は現行の import と次に必要な ModularForms から推定する。依存の追加時には必要なら scripts/cloud_deps.py の pending に次の対象を加える。ビルドは作業段階で行う。キャッシュが壊れたら環境のキャッシュを更新してから再セットアップする。

## タスクの開始文

> AGENTS.md と research/PLAN.md に従い、S3xS3.exists_k_trivial の無条件証明を完遂するまで進めて下さい。前回の到達点を実際の Lean 宣言で確認し、最初の未解決の入力を証明して呼び出し側に接続して下さい。既存プロジェクトを優先し、検証済みの区切りごとに保存し、そのまま次の証明へ進んで下さい。完了は bash scripts/cloud.sh finish の成功と命題の独立照合を条件とします。

新しいタスクでは最新の保存済みブランチを使う。差分しか返せない環境では、未反映の差分を失わないよう同じタスクで続行する。別のタスクを main から開始する前に main への反映を確認する。自動で別タスクを発行する仕組みはない。

## 作業と検査

| 用途 | リポジトリ直下から実行 |
| --- | --- |
| 本体の一部 | `bash scripts/cloud.sh core build S3xS3.Decagon.Belyi` |
| 外部依存を含む部分 | `bash scripts/cloud.sh bridge build Continuation` |
| 次の上流定理 | `bash scripts/cloud.sh bridge build SphereSixComplex.Prerequisites.Periods.Uniformization.ModularJ.ModularForms` |
| 上流の型と公理 | `bash scripts/cloud.sh bridge env lean --stdin < scripts/modular-j.lean.in` |
| 既存部分のビルド・公理表示・再検査 | `bash scripts/cloud.sh check` |
| 最終判定 | `bash scripts/cloud.sh finish` |

既定は LEAN_NUM_THREADS=1。メモリに余裕があるときだけ並列度を上げる。全検査と他の Lean プロセスを並走させない。上流の全解答を一括でビルドしない。check の公理表示は目視で確認する。新しいモジュールは集約 import または Bridge の対象と replay リストに加える。

完成時には Bridge/Final.lean を Lean ライブラリ Final として Bridge/lakefile.toml に登録し、`theorem S3xS3.exists_k_trivial : S3xS3.Target` を証明する。finish は現行検証に加えて Statement.lean の SHA-256、Final の再検査、定理の型と依存公理を検査する。許す公理は propext、Classical.choice、Quot.sound のみ。v0.2 では Final がないため finish は失敗するのが正しい。合否だけで証明内容のレビューを省略しない。
