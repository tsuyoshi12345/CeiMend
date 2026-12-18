# CeiMend

Solidity のスマートコントラクトから、CEI パターン（Checks-Effects-Interactions）の違反を見つけて直すツールです。

1. **違反を見つける。** solc の AST から関数ごとに制御フローグラフを作り、外部呼び出し（Interaction）の後に状態の書き込み（Effect）が起こりうるかを、モデル検査器 NuSMV で判定します。違反なら、その道をソースの行番号つきで出します。
2. **直す。** 違反の関数について、書き込みを外部呼び出しの前へ移す修正（文の並べ替え、読んだ値の退避、失敗したときの復元など）を作ります。直せないときは、直せない理由を出します。
3. **同じ動作かを確かめる。** 元のコントラクトと修正後のコントラクトを、記号実行器 hevm の同値性検査で比べます。外部呼び出しは両側で同じ置き換え（stub）にして比べます。同じ動作だと確かめられた関数の修正だけを、修正済みソースとして書き出します。

## 必要なもの

| もの | 版 | 使う所 |
|---|---|---|
| Node.js | 22.6 以上 | 本体（TypeScript をそのまま実行します） |
| solc | 入力の pragma に合う版 | コンパイル。solc-select・`~/.svm`・PATH から探します |
| NuSMV | 2.6.0 | 違反の判定と修正 |
| z3 | — | 依存の辺の精密化（無ければ飛ばします）。hevm も PATH の z3 を使います |
| hevm | 0.58.0 | 修正の前後の同値性検査（無ければこの段を飛ばし、修正済みソースを書きません） |
| bitwuzla | — | 任意。PATH にあれば、hevm の比べに使います |

動作を確かめたのは macOS（Apple Silicon）です。

## 導入

```bash
git clone <このリポジトリの URL>
cd <クローンしたフォルダ>
npm install
```

`npm install` は solc-typed-ast（修正済みソースの書き出し）と node-pty（hevm の起動）を入れ、node-pty の `spawn-helper` に実行権を付けます。node-pty は 1.2.0-beta.19 に固定しています。1.1.0 は macOS で起動のたびに擬似端末の記述子を閉じず、1 つのプロセスで hevm を数百回起動すると起動できなくなるためです。

### solc

```bash
pip3 install solc-select
solc-select install 0.8.28   # 入力の pragma に合う版
```

CeiMend は pragma を満たす版を新しい順に試し、コンパイルが通った版を使います。合う版が入っていなければ、入れるコマンドを出して止まります（自動では入れません）。`--solc <版|パス>` で固定もできます。

### NuSMV の導入

公式のプリビルドは 2.6.0 が最新で、Homebrew には無いため、配布の tarball を展開します。macOS 版は x86_64 ですが、Apple Silicon でも Rosetta 2 で動きます（無ければ `softwareupdate --install-rosetta`）。

```bash
cd "$(mktemp -d)"
curl -fsSLO https://nusmv.fbk.eu/distrib/NuSMV-2.6.0-macosx64.tar.gz
mkdir -p ~/.local/opt && tar -xzf NuSMV-2.6.0-macosx64.tar.gz -C ~/.local/opt
# → ~/.local/opt/NuSMV-2.6.0-Darwin/bin/NuSMV
```

Linux は `NuSMV-2.6.0-linux64.tar.gz` です。CeiMend は `--nusmv <パス>` → 環境変数 `CEIMEND_NUSMV` → PATH の `NuSMV` → `nuXmv` → `~/.local/opt/NuSMV-*/bin/NuSMV` の順に探します。

### z3・hevm

```bash
brew install z3
```

hevm は 0.58.0 の静的バイナリ（macOS arm64 なら `hevm-arm64-macos`）を [argotorg/hevm](https://github.com/argotorg/hevm) のリリースから取り、実行権を付けて PATH の通った場所に置きます（例: `~/.local/opt/hevm-0.58.0/hevm` に置き、`~/.local/bin/hevm` にリンクを張る）。CeiMend は `--hevm <パス>` → 環境変数 `CEIMEND_HEVM` → PATH の `hevm` → `~/.local/bin/hevm` の順に探します。

## 使い方

```bash
node ceimend.ts <file.sol>
node ceimend.ts <file.sol> --contract <契約> --function <関数> --format text
node ceimend.ts <file.sol> --equiv off                     # hevm の段を回さずに修正済みソースを書く
node ceimend.ts <file.sol> --hevm-time 1800 --hevm-mem 12  # hevm の 1 回の比べの時間（秒）とメモリ（GB）の上限
node ceimend.ts --help
```

hevm には既定で時間とメモリの上限がありません。判定の出にくい契約では長く回り、メモリを使い続けることがあるので、多くのファイルを回すときは `--hevm-time` と `--hevm-mem` を付けてください。

## 出力

結果は `output/<入力ファイル名>/` に書きます（`--out <フォルダ>` で変えられます）。

| ファイル | 中身 |
|---|---|
| `report.txt` | 関数ごとの判定・修正・直せなかった理由（人が読む形） |
| `report.json` | 同じ内容の機械が読む形 |
| `fixed/<ソース>` | 修正済みソース。hevm の段で元と同じ動作だと確かめられた関数の修正だけを当てます |
| `equiv/` | hevm の段の記録（stub を当てたソース・バイトコード・hevm の出力） |
| `cfg.mmd`・`smv/`・`nusmv/`・`validate/`・`move/`・`smt/` | 制御フローグラフ、NuSMV の入力と出力、修正の依存のグラフ、z3 への問い |

ほかのファイルとオプションは `node ceimend.ts --help` にあります。

## ライセンス

MIT License（[LICENSE](LICENSE)）。
