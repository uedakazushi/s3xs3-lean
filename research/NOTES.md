# 正則体積形式の形式化　数学と実装の対応

2026-12-27 / v1.0　[研究方針](PLAN.md)・[文献判定](https://github.com/uedakazushi/reids-fantasy/blob/8c8b1285f1046e4146375f15c01bd2580d4c96d4/research/NOTES.md#標準束自明な一個の積についての文献判定)・[別稿](https://github.com/uedakazushi/reids-fantasy/blob/8c8b1285f1046e4146375f15c01bd2580d4c96d4/papers/volume-sphere.tex)・[整数計算](../scripts/volume_decagon.py)

## 目標を固定する

[Final](../Bridge/Final.lean) で証明したのは、標準の滑らかな $S^3\times S^3$ に至る所消えない正則三形式をもつ複素構造が**一つ**存在すること。別稿定理 1.1 の存在部分に限る。$a(X)=1$、双有理型による区別、倉西環、正則接触形式、任意の捩れ群、$\partial\bar\partial$ 補題はこの定理の対象外である。

- 標準積を実四次元 Euclid 空間の単位球面の二つのコピーの直積とし、積の滑らかなアトラスを固定する。複素モデルは `EuclideanSpace ℂ (Fin 3)` とする。構成した $X$ の複素解析アトラス、正則体積形式、実アトラスと標準積の間の `Diffeomorph` を一緒に与える。最後にアトラスと形式を標準積上へ移す。実モデルは別々のまま恒等微分同相を要求する。[移送の同値定理](../Bridge/Transport.lean) を Lean で証明した。
- [MO 438252 の Lean 問題文](https://github.com/lefttosolve2/open-math-agents/blob/b3ed6a6c34e79948845d7f88a96a6ab699121aec/statements/mo-438252.lean) は単連結、コンパクト、複素次元三、標準束自明、**有理係数**の $b_2=0,b_3=2$ を要求する。末尾は未証明。[公開状況](https://lefttosolve.com/p/mo-438252) も参照。この問題文から三形式の定義を移した。今回の Lean の定理は標準積に対するものであり、外部の問題文の任意の宇宙レベルへの移送や係数の有理化は扱わない。別稿定理 1.4 の $r>1$ も同じ Betti 数をもつので目標を置き換えられない。
- [Correia の別問題の定義](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-230655/statement.lean) と[解説](https://www.tomdco.com/research/v0.0.202612030006/mo-230655) に合わせ、座標の像に零を取らない正則関数 $a_i$ を置く。$g_{ji}=\phi_j\circ\phi_i^{-1}$ の定義域全体で
  $a_i(z)=a_j(g_{ji}(z))\det_{\mathbb C}Dg_{ji}(z)$
  を要求する。[Volume](../S3xS3/Volume.lean) でこれと接空間版の同値および相互の復元を証明した。問題文の定義を移して使い、未証明の外部問題は import しない。

**検証範囲**　[README](../README.md) と [Audit](../Audit.lean) を参照。以下は別稿の $r=1$ に対する別証と、比較のための他の計算方法である。元の別稿はこの短縮案に依存しない。

## 既存ライブラリの利用と候補

基準は [sphere-six-complex の固定版](https://github.com/deancureton/sphere-six-complex/tree/b783b990d46c5f5ce02a4ecbbb2c02408b452cde) の [lakefile](https://github.com/deancureton/sphere-six-complex/blob/b783b990d46c5f5ce02a4ecbbb2c02408b452cde/lakefile.toml)。Lean `v4.35.0-rc3`、mathlib `6b7abb3c7686292736be2955bd3eb9ebf63b456a`、DifferentialGeometry `67e3631e3b8f532a31ac2375b2d50a4369044eec`、[SmoothSixSphere](https://github.com/deancureton/lean-proofs/tree/613af5fc94f43562c18d4e9ae8936beebaaf1b29/Wikipedia) `613af5fc94f43562c18d4e9ae8936beebaaf1b29`。[Bridge](../Bridge/) でアトラス移送、実スカラーへの制限、Cayley 変換、平方根、正規化モジュラー関数の一意化を直接使用した。以下の表には別の証明経路で使える候補も残している。実際に接続した宣言は各節と原稿に挙げる。

| 作業 | 関連モジュールまたは宣言 | この問題で補う箇所 |
| --- | --- | --- |
| 問題文と移送 | `ChallengeDefs.lean` の `SmoothlyCompatible`、`ForMathlib.Geometry.Manifold.AtlasTransport` の `isManifold_transportChartedSpace`、`linearRechart_chartAt` | 積モデル、三形式の移送、複素解析アトラス |
| 正則な商と貼り合わせ | `ForMathlib.Geometry.Manifold.Gluing` の `Atlas`、`ClosedRelation`、`Compatibility`、`Quotient` の `Manifold`、`Topology`、`DeckFundamentalGroup` | 各作用の自由性・固有性、貼り合わせのグラフの閉性、形式の降下 |
| 解析 | `ForMathlib.Analysis.Complex.AnalyticSquareRoot` の `exists_analyticOnNhd_sq_eq`、mathlib の `DifferentiableOn.isExactOn_ball`、Cayley 変換 | 上半平面での二回の原始関数、尖点での有界性 |
| 基本群とホモロジー | `VanKampen`、`ForMathlib.AlgebraicTopology.SingularHomology.MayerVietoris` の `ExactSequence`、`MapNaturality` | 基点と向き、六つのループと第七の周回の具体的な語 |
| トーラスと境界 | `SphereSixComplex.Prerequisites.Topology` 以下の `Torus.FourTorusHomology`、`MappingTorus.WangSequence`、`FixedLoopSweep`、`BouquetEulerCharacteristic` | $H_2(T^4)$ の外積との自然な同定、積トーラス、メリディアンの差。ランクだけの定理では不足 |
| 滑らかな手術 | 同じ `Topology` 以下の `Manifold.PoincareDuality`、`PoincareUniversalCoefficients`、`Sphere.Recognition` と下記の `Wikipedia` 各モジュール | 原始類を表す球面の手術、手術後の球面の判定と逆手術 |

**最初の互換性試験**　別の Lean プロジェクト [jacobian-challenge](https://github.com/mrdouglasny/jacobian-challenge/tree/8ce1ec28aed1c78b3b39d0bae26e2858c82f5143/Jacobians/RiemannSurface) の `GenusZeroBackward`、`GenusZeroForward`、`DegreeOneGenusZero` に `genus_eq_zero_of_simplyConnectedSpace`、`exists_degreeOne_of_genus_zero`、`degreeOne_equiv_projectiveLine` がある。最後は因子の条件も必要。この三モジュールの静的 import を追うと Jacobians 108、KirovDolbeault 305 モジュールに達し、Lean は v4.30.0。範囲内に未証明箇所もあるが、当該定理への依存を意味しない。上流の [公理検査](https://github.com/mrdouglasny/jacobian-challenge/blob/8ce1ec28aed1c78b3b39d0bae26e2858c82f5143/docs/axiom-report.txt) は関連定理のもの。今回の証明には六次元球面プロジェクトのモジュラー関数を使い、この別プロジェクトは依存に加えていない。

## 解析側の短縮案

別稿 §§2–6 の $r=1$ の証明で必要なのは六点での周期、拡大の正則性、二方向のメリディアンである。K3 の分類、Hodge 理論、一般の層コホモロジーを形式化する部分を次の具体模型で省く。独立稿 [§11](https://github.com/uedakazushi/reids-fantasy/blob/8c8b1285f1046e4146375f15c01bd2580d4c96d4/papers/sections/contact-sphere.tex) の**幅一のチャート**を五回使う。接触例を直接採用すると実境界を越す周期の横断性とその符号が別に必要になる。

### 1　標識付きの底と重さ三の形式

上半平面の理想十角形の頂点を順に
$\infty,-2,-1,-1/2,0,1/2,1,3/2,2,3$
とし、隣接点を双曲測地線で結ぶ。列ベクトルと左作用を用いる。

$$
(v_1,\ldots,v_6)=((-2,1),(-1,2),(1,2),(3,2),(3,1),(1,0)),\quad
n=(1,1,1,1,1,19),\quad
A_i x=x+n_i\det(v_i,x)v_i .
$$

最初の五つの $v_i$ の表す頂点で右の辺を左へ移す。残りの頂点は一軌道で、$A_1\cdots A_5=\left(\begin{smallmatrix}1&-19\\0&1\end{smallmatrix}\right)$。六つの端を埋めると頂点6、辺5、面1で、辺の像は木になる。**多角形から直接証明する場合の課題**は辺の両側の座標、端の帯と一本の円周、自由で固有不連続な作用と基本領域、正向きの周回と積の順序。行列の積が単位であるだけではこれらは出ない。一般の多角形定理の代わりに五対の半円領域の交わりを調べ、貼った曲面で直接解析接続する方法も使える。

**採用した標識の構成**　[有限置換](../S3xS3/Decagon/Dessin.lean) は五枚の扇と三枚の外側の三角形の24本の向き付き辺に対して、巡回、対合、連結性、端の分解と各端の帰還行列を検証する。辺の対応は両端の原始ベクトルで符号を許し、幅19の帰還は符号まで固定した。有限置換だけでは作用の固有性や基本領域は得られない。これらを前提とせず、次の有理関数による被覆を用いる。

[Schütt–Top の命題1.1](https://arxiv.org/pdf/math/0510063v1)（Iron、Shioda）の $f,g$ と五次式を $A=f,B=2g,D$ として $J=4A^3/(-27D)$ とする。[有理関数の計算](../S3xS3/Decagon/Belyi.lean) では $A,B,D$ の根数と単純性、$J$ の有限部の臨界値、分子の重複度、分母との次数差19を Lean で確認した。[上流の exactNormalizedModularJUniformization](https://github.com/deancureton/sphere-six-complex/blob/b783b990d46c5f5ce02a4ecbbb2c02408b452cde/SphereSixComplex/Prerequisites/Periods/Uniformization/ModularJ/ModularForms.lean) はビルドと公理検査を済ませた。楕円点を含む被覆には [Scaled](../S3xS3/Decagon/Scaled.lean) のスケール変数を用いる。[MarkedCover](../Bridge/MarkedCover.lean) の `Sheet` は $(E_4,2E_6)$ の持ち上げで、$T=1/x$ が `Marked` を満たす。導関数の計算と被覆の証明は原稿の標識の節を参照。標識は二生成元の同時共役まで決定した。[Fukae 表 No.112](https://arxiv.org/pdf/math/0205062) との幅の照合には依存しない。

[SheetAction](../Bridge/SheetAction.lean) は正則値上で経路を持ち上げ、生成元の推移性を示す。[CuspCoordinates](../Bridge/CuspCoordinates.lean) の `Chart` は逆数座標の尖点での正則な局所表示を記録する。[Rigidity](../S3xS3/Decagon/Rigidity.lean) と [Marking](../Bridge/Marking.lean) が二置換を同時に同定し、五つの単純極の順序も定める。[Frames](../Bridge/Frames.lean) の `Marking.base` は辺番号6のシートで、`Marking.parameter` が六端を与える。右作用は前合成、巡回・対合はそれぞれ `modularOne`・`modularTwo` の逆元、端をたどる置換は $z\mapsto z-1$。正の周回には `conjugate` の正の平行移動を使う。`Marking.stabilizer` は符号を許した安定化群の記述である。

この逆数座標 $T$ と有限の尖点値 $a_i$ を用いる。$t\in\mathbb H$ として

$$
 f(t)^2=\frac{T'(t)^3}{\prod_{i=1}^6(T(t)-a_i)} .
$$

$T$ の一位の極では分子・分母の極の次数はともに六で相殺する。他の内点でも右辺は正則単元。尖点を無限遠に移した枠で $q=\exp(2\pi i t/n_i)$ とすると $T-a_i$ は $q$ の単元倍で、右辺の位数は二。従って上半平面での平方根は各尖点で一次に消え、正の冪単持ち上げで符号の指標は生成元ごとに自明になる。[FourierRoot](../Bridge/FourierRoot.lean) で `Root.expansion` と `Root.weight` を証明した。従って $f(Mt)=(ct+d)^3 f(t)$ で、生成群に負の単位行列は入らない。

### 2　二つの原始関数と整数拡大

[Primitives](../Bridge/Primitives.lean) の `Marked.exists_primitives` は、上半平面上で各点が単純極か、正則で導関数非零かつ六値を避けるという局所仮定から、極での相殺・平方根・以下の二段の原始関数を与える。`PrimitiveData.nonzero_projection` は任意の積分定数に対する射影の非消滅を示す。座標と原始関数の同時存在は `Sheet.exists_marked_primitives` で証明済み。[CuspIntegrals](../Bridge/CuspIntegrals.lean) で $q$ の正則関数を積分し、[CuspLimits](../Bridge/CuspLimits.lean) で共通極限から六周回を閉じた。

$dF=f(t)(t,1)^{\mathsf t}dt$ と $dh=\det(F,dF)$ を順に積分する。各尖点の枠で $F$ は定ベクトルと $O(q(1+|\log q|))$ の和。特に $F(A_i t)=A_i F(t)+k_i v_i$ で、極限 $F^{(i)}$ は $n_i\det(v_i,F^{(i)})=-k_i$ を満たす。$h$ の変化は微分してから同じ極限で定数を決めると

$$
 h(A_i t)-h(t)=\det(k_i v_i,A_iF(t))+k_i^2/n_i .
$$

実際、微分で残る項は $d\det(k_i v_i,A_i F)$ である。尖点で $A_i F^{(i)}=F^{(i)}-k_i v_i$ となり、$h$ の一周の差は零に収束する。これが定数項の符号を決める。

$F$ の積分定数で $k_1=k_6=0$ とし、$w_i=A_1\cdots A_{i-1}v_i$ とおく。周回の積から

$$
 \sum_i k_i w_i=0,\qquad
 \sum_i k_i^2/n_i+\sum_{i<j}k_i k_j\det(w_i,w_j)=0 .
$$

第一式の解は $k=(0,A,2A+3B,A+7B,4B,0)$ で、第二式は $-2(A^2-AB+5B^2)=0$。整数拡大では各平行移動が $n_i\mathbb Z v_i$ に入るものを扱うので、$\det(v_1,v_6)=-1$ から整数上でもこの規格化ができる。$A=B=0$ なら $(F_1-tF_2)^3 f$（ここで添字は成分）は一価で各尖点で零になり、コンパクト性から恒等的に零。$F_1-tF_2$ の微分は $-F_2dt$ なので $dF\ne0$ に反する。従って $B\ne0$、$\tau=-A/B$ は非実である。ここで $h$ を使う目的は符号数や二重積分を使わずにこの非実性を証明することである。

$k=A k^1+B k^2$、$C_i^j=k_i^j v_i$、$L_t(x)=x_1-tx_2$ と書く。$(z,w)$ の周期を $(0,L_t(\mathbb Z^2))$、$e_1=(1,0)$、$e_2=(\tau,-L_t(F/B))$ とし、$M=A_i$ の作用を
$(z,w)\mapsto(z,(ct+d)^{-1}w+L_{Mt}(C_i^1)z)$
とする。$L_{Mt}(Mx)=L_t(x)/(ct+d)$ より二つの周期のずれは $C_i^1,C_i^2$ に対応し、$f(t)dt\wedge dz\wedge dw$ は不変。必要なら第二基底元と第二列の符号を同時に変える。各端で $(I-M)x=C_i^1,(I-M)y=C_i^2$ の整数解を取り、不変な持ち上げに替えて $w-L_t(x)z$ を使う。$-L_t(F/B+\tau x-y)$ が一価正則に延びることは、尖点枠で括弧内の極限が固定直線に入り残部が対数を掛けても零に収束することから示す。

[Period](../S3xS3/Decagon/Period.lean) の `period_of_fixed` は各端の係数を幅で割って記録する。上の二つの周回式が定める六変換の合成に固定点があり、平行移動で全係数を消せないと仮定すると、規格化したパラメータの一意性と $\tau^2+\tau+5=0$ および非実性を与える。[Torus](../S3xS3/Decagon/Torus.lean) では格子全体の対応と商の同相、四つの円の積による標識とその変換を証明した。[Family](../S3xS3/Decagon/Family.lean) は連続な周期の下で、標識付きの底上の変動する格子による商を直積と同定する。これだけでは複素多様体の大域的な商は得られない。

[Continuation](../Bridge/Continuation.lean) の `Cusp` は $g$ の一次分数変換の式、上半平面への写像、分母の非消滅、重さ三の等式、ある点列とその像での三原始関数の共通極限および極限が決める係数を記録する。コードの係数は本文の $k_i/n_i$ である。`fixed_from_six` はこの局所条件と微分方程式から六変換の閉性を証明する。`family_from_six` はさらに非自明性を仮定して標識付き上半平面での族と固有性を与える。[CuspMaximum](../Bridge/CuspMaximum.lean) の `Invariant.zero` と [Nontrivial](../Bridge/Nontrivial.lean) の `Six.nontrivial` でこの仮定も解消し、`exists_marked_family` を得た。コンパクト化の構成には依存せず、切り詰めた基本領域と上半平面の最大値原理を用いる。尖点の計算と証明は原稿の「尖点の展開と周期の非自明性」を参照。

[Normalized](../Bridge/Normalized.lean) と [Periods](../Bridge/Periods.lean) は規格化した二原始関数の差から任意の群要素に対する二つの整数列を一意に復元し、六生成元での作用を既存の行列 $B_i$ と同定する。[BaseCover](../Bridge/BaseCover.lean) の `Marking.covering` は楕円点を含めた底の被覆を与える。[Regular](../Bridge/Regular.lean) の `Six.Regular` はこの群での商で、Hausdorff、第二可算、底への射影が固有である。[RegularAtlas](../Bridge/RegularAtlas.lean) は [Presentation](../S3xS3/Presentation.lean) を適用して正則三形式まで構成した。局所同相写像からのアトラスの生成と係数の検査が分離され、充填にも同じ仕組みを適用できる。

[CuspGauge](../Bridge/CuspGauge.lean) の `localBasis` は格子を各端で整係数の Jordan 形に直す。幅19では恒等行列。正則な枠で格子の二つの周期は $(1,0),(\tau,v(q))$ となり、$v$ は零で正則である。残る二周期は $(0,1),(0,-t)$ で、$q=\exp(2\pi i t/n_i)$。

[Jacobian](../S3xS3/Decagon/Jacobian.lean) の `regular_volume` は三角型の正則座標変換の芽について三形式の変換則を証明した。`node_volume` は順序 $(q,z,x)$ で $dq\wedge dz\wedge dx/x=dx\wedge dy\wedge dz$ を $x\ne0$ で保証する。この式により中心にも使える係数候補が得られる。

### 3　充填と貼り替え

[Collar](../Bridge/Collar.lean) の `Six.Disc.point` は穿孔円板上で局所格子を法とした表示を与える。[CollarVolume](../Bridge/CollarVolume.lean) が正則部分とのヤコビアンを計算する。[Patch](../S3xS3/Patch.lean) と [Gluing](../S3xS3/Gluing.lean) はこの開集合上の同値関係の閉包で貼り合わせる。節点を含む座標では対数を選ばずに重なりを記述できる。遷移の存在と局所単射性の証明は原稿「閉包による貼り合わせ」を参照。

幅一は [Nodal](../Bridge/Nodal.lean) の一枚、幅19は [WideCharts](../Bridge/WideCharts.lean) の二枚の座標を使う。周期の還元によるコンパクトな代表は [NodalCompact](../Bridge/NodalCompact.lean) と [WideReduction](../Bridge/WideReduction.lean)。[Translation](../Bridge/Translation.lean) の平滑点では第二周期を対数の一周分だけ平行移動する。これらを [Model](../Bridge/Model.lean) に統合し、[CompactModel](../Bridge/CompactModel.lean) でコンパクト性と体積形式を証明した。単連結性やホモロジーはこの存在証明に仮定していない。

単連結性は [SimplyConnected](../Bridge/SimplyConnected.lean) で証明した。[TauCeti の普遍被覆](https://github.com/TauCetiProject/TauCeti/blob/6175f404ffd431300a382afacd94be0098a45e25/TauCeti/AlgebraicTopology/UniversalCover/Covering.lean) に零切断を持ち上げ、ファイバー方向の線形な道で広げる。[ThinCycles](../Bridge/ThinCycles.lean) で前半の全周期、[WideCycle](../Bridge/WideCycle.lean) で幅19の二切断の差、平滑点で $e_2$ の周期が消える。座標の収縮と稠密性による切断の延長は [Lifts](../S3xS3/Lifts.lean)。詳細は原稿参照。[ModelPoincare](../Bridge/ModelPoincare.lean) は第一 Hurewicz 定理と整数双対性から $H_0,H_1,H_5,H_6$ を決定し、$H_2=0$ の下で $H_4=0$ と $H_3$ の捩れなしを示す。前提の $H_2=0$、有限生成性、Euler 数零は下記で解消した。

## 整数位相を小さい行列で検証する

[volume_decagon.py](../scripts/volume_decagon.py) は `python3 scripts/volume_decagon.py` で実行する。必要なのは Python 3 と SymPy。[Integral](../S3xS3/Decagon/Integral.lean) では $[R\ S]$ の逆を上下 $Q,D$ に分け、積の五等式を `decide +kernel` で証明した。ここから `exact_RD`、グラフの鎖模型の `cycle_iff` と `kill_cycles` を得る。[Exterior](../S3xS3/Decagon/Exterior.lean) の `mem_variations_iff` と `kill_fibre` は六つの小行列式を座標とした整数外積の関係。実際のモデルへの適用には、以下のグラフによる説明を双対化して使用した。グラフや相対群そのものの同定は Lean の前提に含めていない。

$B=\mathbb Z^2\oplus\mathbb Z^2$ の後ろ二成分の基底を $e_1,e_2$ とする。$v_i=(p_i,q_i)$ を前半に入れ、
$d_i=(-q_i,p_i,k_i^1,k_i^2)$、$B_i=I+n_i v_i d_i$ とする。$k_6^1=k_6^2=0$。周回を右から先にたどり、ファイバーを運ぶ行列が $B_i$ となる向きでグラフに印を付ける。被覆変換と持ち上げた道の帰還写像が逆になる場合は生成ループを逆向きに取る。第七端の周回は積またはその逆を使う。

1. 七つの端を除いた部分 $P$ は切断をもち、底は六円のブーケに収縮する。各端のメリディアンで底の群を消し、$B_i-I$ の像で前半を、二つの切断の差と $o$ の貼り替えで後半を消して単連結性を得る。別稿 §6 と同様に $H_2(X,P)=\mathbb Z^8\to H_1(P)=\mathbb Z^8$ が同型なら $H_2(P)\to H_2(X)$ は全射。相対群は二重曲線を除く操作が次数二に影響しないことと、八成分の横断円板で計算する。除去には実余次元四の管状近傍と切除を使う。
2. グラフの辺を切った Mayer–Vietoris 完全列で $H_2(P)$ のファイバー部分を除いた群を $\ker[B_i-I]_{i=1}^6\subset B^6$ と同定する。六端の積トーラスから各成分の $\ker d_i$ が消える。各 $d_i$ は原始なので、残りは $D=(n_i v_i)_i:\mathbb Z^6\to\mathbb Z^2$ の核。第七端の積トーラスは各辺に到達するまでの輸送を含む行 $R_i=d_iB_{i+1}\cdots B_6$ で与えられる。巻き数による差はファイバー部分に入る。以下の整数等式から $\ker D=\operatorname{im}R$ が従う。

$$
 S=\begin{pmatrix}-2&-3\\2&4\\-1&-2\\0&0\\0&0\\0&0\end{pmatrix},\qquad
 DR=0,\quad DS=I_2,\quad \det[\,R\ S\,]=1.
$$

3. ファイバー部分は $\bigwedge^2 B$ の余不変群から来る。前半の標準面積元を $\omega$ とする。$i\le5$ で $d_i(x)=1$、$d_i(e_a+y)=0$ となる前半の $x,y$ をとり、$x\wedge(e_a+y)$ の変化から $v_i\wedge e_a-k_i^a\omega=0$。$a=1$ の最初の三関係の列 $(-k_i^1,p_i,q_i)^{\mathsf t}$ の行列式は一。従って $\omega$ と前半の $e_1$ との積が消え、$v_1,v_2,v_3$ が前半を張るので $a=2$ の混合項も消える。最後に幅19の両メリディアンと $e_2$ の積の差で $(e_1+jv_6)\wedge e_2$ が消える。以上の積トーラスが充填側で境界になること、差がこの外積を与えることは行列の計算とは別に証明する。
4. 滑らかなトーラスと各局所充填の Euler 数が零であることを、既存の写像トーラス・ブーケの計算、中心への収縮または被覆の加法性で示す。単連結性、整数 $H_2=0$、$\chi=0$ から双対性と普遍係数定理で $H_3=\mathbb Z^2$。この段階で最小 Betti 数の目標が得られる。

### 二次コサイクルの降下で解決した部分

[ModelHtwo](../Bridge/ModelHtwo.lean) の `Six.hTwo` と `integral_volume_model` を検証した。整数係数で捩れも含めて $H_2=0$。証明は[原稿](../papers/s3xs3-lean.tex)の「二次コサイクルと整数第二ホモロジー」。グラフの実現や積トーラスの外積との比較の代わりに [CochainFlux](../Bridge/CochainFlux.lean) の交換子と [PeriodErrors](../Bridge/PeriodErrors.lean) の周回のずれを使い、[Alternating](../S3xS3/Decagon/Alternating.lean) と [DualCycles](../S3xS3/Decagon/DualCycles.lean) の双対形を適用する。

- [UniversalTwo](../Bridge/UniversalTwo.lean) の係数は $C_2/∂C_3$。可縮な空間からの引き戻しに解が存在すれば十分。[SmallTriangles](../Bridge/SmallTriangles.lean) で上流の開被覆の擬同型を利用する。未規格化の鎖なので [Prism](../Bridge/Prism.lean) で静止したホモトピーの寄与を差し引く。
- 交換子は最初は各ファイバーで測る。標識付きの全空間には平滑点の穿孔があるので、そこでの積分可能性を先取りしない。[CuspCaps](../Bridge/CuspCaps.lean) の幅19の二切断の差から全交換子が消え、[CentralCaps](../Bridge/CentralCaps.lean) で平滑点のずれを戻せる。この順序で [PeriodPrimitive](../Bridge/PeriodPrimitive.lean) の全空間での積分が成立する。
- [EightDiscs](../Bridge/EightDiscs.lean) の八円板と [BoundaryMaps](../Bridge/BoundaryMaps.lean) の各軸を比較する。幅19の第二座標では二切断が逆順になる。[GlueEdges](../Bridge/GlueEdges.lean) では全ての重なりを連結と仮定する必要はない。
- [ModelFinite](../Bridge/ModelFinite.lean) の `Six.homologyComparison` で Wikipedia の整数加群版から加法群版へ移る。DifferentialGeometry の係数は持ち上げた整数なので、そちらには上流の `IntegralSingularComparison.homologyIso` を使う。両者を定義的に同一視しない。

### Euler 数の計算

[ModelEuler](../Bridge/ModelEuler.lean) の `Six.euler_zero`、`Six.hThree`、`homology_volume_model` を検証した。証明は[原稿](../papers/s3xs3-lean.tex)の「周期方向の切断と Euler 数」。

- [EulerOpen](../Bridge/EulerOpen.lean) の `Euler` は整数ホモロジーの有限生成と次数上界も含む。[DimensionBound](../Bridge/DimensionBound.lean) の `Six.open_bound` を用いて開集合の和を取る。通常部分では [CoreEuler](../Bridge/CoreEuler.lean) の `Six.core_product` が各凸開集合上の自明化を与える。
- [ShrinkTube](../Bridge/ShrinkTube.lean) で非コンパクトな層に沿う連続な正の半径を選ぶ。[EulerTube](../Bridge/EulerTube.lean) の `NormalChart.Along` は層のパラメータが単射でない場合にも使える。[PeriodCuts](../Bridge/PeriodCuts.lean) の `Stratum.Periodic.add` が周期を切った開被覆から層全体を加える。
- [EndStrata](../Bridge/EndStrata.lean) から [ThinStrata](../Bridge/ThinStrata.lean)、[BroadStrata](../Bridge/BroadStrata.lean)、[BroadEuler](../Bridge/BroadEuler.lean) で七つの端に適用する。幅19では斜めの対数座標を [AxisCharts](../Bridge/AxisCharts.lean) で使い、第一座標の周期 $1/19$ と対角に掛かる位相を処理する。

## 微分同相への最後の手術

一般の六次元分類は使わず、原始的な三次元球面一本を手術する。手術とイソトピーには上記固定版の [HopfProblem](https://github.com/deancureton/lean-proofs/tree/613af5fc94f43562c18d4e9ae8936beebaaf1b29/Wikipedia/HopfProblem)、[NoExoticSixSphere](https://github.com/deancureton/lean-proofs/tree/613af5fc94f43562c18d4e9ae8936beebaaf1b29/Wikipedia/NoExoticSixSphere)、[SmoothSixDPoincare](https://github.com/deancureton/lean-proofs/tree/613af5fc94f43562c18d4e9ae8936beebaaf1b29/Wikipedia/SmoothSixDPoincare) を使った。手術後の六次元球面の判定と逆手術を接続し、元のモデルと標準積の微分同相を構成した。

1. [MiddleSphere](../Bridge/MiddleSphere.lean) の `Six.piTwo`、`Six.primitive_sphere` は第二・第三 Hurewicz 同型と `SmoothCube.integralClassRepresentative` による。[InternalNormal](../Bridge/InternalNormal.lean) の `Surgery.retraction` を `TripleParameters.exists_embedded_sphere_representative` に渡す。上流の `FramedRepresentative.exists_framed_face_of_embedding` は周囲の法束全体の枠を要求する。ここでは二つの接空間への射影の差から内部法枠を作り、`exists_embedded_internalSphereTube` へ直接渡す。[FramedTube](../Bridge/FramedTube.lean) と [PrimitiveFace](../Bridge/PrimitiveFace.lean) がこの方法で原始類の枠付き埋め込みを与える。
2. [HandlePair](../Bridge/HandlePair.lean) の鍵は二つの完全列で同じ `SurgeryPairBody.Space` を使えること。交叉写像の計算が不要になる。[SurgeryDual](../Bridge/SurgeryDual.lean) で新側の接続写像の非消滅を双対性から得た。第二ホモロジーに捩れが残らないことには、第四コホモロジーを計算する際、低い全次数の自由性を要求すると循環する。[LocalDual](../Bridge/LocalDual.lean) の `cohomology_succ` は直前の次数だけの自由性を使う。[SurgeryModel](../Bridge/SurgeryModel.lean) の `Six.surgery` が実座標の選択から滑らかな手術と単連結性・全次数の整数ホモロジーまでを与える。証明は原稿の「原始類に沿う手術」。
3. [EmbeddedBelt](../Bridge/EmbeddedBelt.lean) で $S^6$ 上のベルト球面と標準の二次元球面のホモトピーを得る。[InverseSurgery](../Bridge/InverseSurgery.lean) の `Surgery.inverse_surgery` では、これを上流の `TwoSpherePerturbation.exists_native_isotopy_of_two_sphere_homotopy` に渡す。芯上で一致しても、その近傍の微分同相はまだ決まらない。[SurgeryBelt](../Bridge/SurgeryBelt.lean) と [StraightCoordinates](../Bridge/StraightCoordinates.lean) が必要な一様半径までの一致を与える。
4. [AmbientGerm](../Bridge/AmbientGerm.lean) の `deform` は近い二時刻の間で局所逆と滑らかな切断関数による時刻変更を使い、コンパクト性と区間の連結性でつなぐ。[TubeLinearization](../Bridge/TubeLinearization.lean) で法微分まで変形し、[BeltFrame](../Bridge/BeltFrame.lean) で `OrthogonalSecondHomotopy.rankFour_nullhomotopic` と直交化により定数まで縮める。
5. [BeltCoordinates](../Bridge/BeltCoordinates.lean) と [AlignedSurgery](../Bridge/AlignedSurgery.lean) で、上流の `FramedSurgery.SmoothBoundaryData.oldPartial_target` により補集合を同一視し、得られた写像を芯まで両方向に延長する。第二因子の逆立体射影に入れるベクトルは mathlib の規格で二倍する。座標と重なりの式は原稿の「逆手術と標準積」。
6. [Final](../Bridge/Final.lean) の `Six.product_diffeomorph` で [SmoothSixSphere.nonempty_diffeomorph](https://github.com/deancureton/sphere-six-complex/blob/b783b990d46c5f5ce02a4ecbbb2c02408b452cde/SphereSixComplex/Prerequisites/Topology/Sphere/Recognition.lean) を手術後の空間に適用する。有限個のチャートから第二可算性が従う。$h$ コボルディズム定理による球面との同相を [noExoticSixSpheres](https://github.com/deancureton/lean-proofs/blob/613af5fc94f43562c18d4e9ae8936beebaaf1b29/Wikipedia/NoExoticSixSphere/Classification.lean) に渡すことで、手術のアトラスそのものに対する微分同相を得る。これを逆手術に渡し、`Six.product_of_real` で実六次元座標から複素座標を実数体上に制限したアトラスへ戻す。`Six.exists_six` と `Six.target` を用いると、モデルも微分同相も引数に残らない。

## 固定した命題と依存の検査

[Independent](../S3xS3/Independent.lean) は mathlib のみから目標を定式化する。[Comparison](../S3xS3/Comparison.lean) で固定した問題文と照合した。複素モデルは境界をもたないので、拡張チャートと通常のチャートの像は一致する。この像の開性と `contDiffOn_omega_iff_analyticOn` により、像上での $C^\omega$ 条件は各点の近傍での解析性と同値になる。標準積上の恒等写像の両方向の滑らかさを各々要求する。逆写像の恒等性は元の微分同相の点ごとの等式と右逆性から従う。

[検証手順](../CLOUD.md) の `bash scripts/cloud.sh finish` は本体と Bridge のビルドおよび再検査、[問題文](../S3xS3/Statement.lean) の SHA-256 と [Lean による型・公理の検査](../scripts/finish.lean.in) を行う。`python3 -B scripts/audit-final.py` は [独立命題への適用](../scripts/independent.lean.in) と [上流の検証方法](https://github.com/deancureton/sphere-six-complex/blob/b783b990d46c5f5ce02a4ecbbb2c02408b452cde/docs/Verification.md) による依存の監査を行う。許すのは `propext`、`Classical.choice`、`Quot.sound` のみ。上流の問題文 `Challenge` と全解答 `Solution` のどちらも import していないことを環境上で調べる。定義集 `ChallengeDefs` はホモロジー等のために使用する。

[書き出した宣言の照合](../CLOUD.md#書き出した証明による追加の照合) は、固定命題を別にコンパイルし、定義の本体を含む比較と別実装のカーネルによる検査を行う。標準カーネルで非公開の定義の本体をすべて同時に読み込むと、上流の二つの証明で検査時間とメモリ使用量が大きく増えた。[分割検査](../CLOUD.md#標準カーネルでの分割検査) はそれらのモジュールで元の import の公開範囲を保つ。公開された型は非公開の宣言と照合し、証明は元の項で検査する。
