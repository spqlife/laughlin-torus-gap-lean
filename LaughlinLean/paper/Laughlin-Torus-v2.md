# 正方形环面玻色 Laughlin 接触模型的统一谱隙
## 复核稿 · 全粒子数估计与双重精确核验

这份候选证明经过多路独立推导和程序交叉检查，尚未经过外部同行审查。配套的 `torus_audit.py` 是独立验证器，用 Python 3.9 或更高版本运行，无需第三方包。它检验有限矩阵和最终常数。环面算子与这些矩阵之间的对应由下文证明。证明中所有有限小数均为精确有理数。

**命题。** 设 $g>0$，正方形环面磁通为整数 $M$，边长为 $\sqrt{2\pi M}\ell_B$。所有玻色子均在最低朗道能级内。把粒子数记为 $n$，$P_{\rm LLL}$ 为多体正交投影。记
$$ H_{n,M}^{\rm phys}=gP_{\rm LLL}\sum_{i<j}\delta_{\mathbb T^2}(x_i-x_j)P_{\rm LLL},
 \qquad H=\frac{4\pi\ell_B^2}g H_{n,M}^{\rm phys}. $$
则对 $M\ge32$，在任意有限粒子数扇区上，下述论证给出
$$ \boxed{H^2\ge 0.145H.} $$
原题取 $M=2N,n=N$。于是 $N\ge16$ 时 $\Delta_N\ge 0.145g/(4\pi\ell_B^2)$。第 7 节说明如何补入 $2\le N<16$。主证明不使用零空间维数、屏蔽定理或关联函数衰减。

**思路和来源。** 采用 OpenAI 的 [A Fock-space inequality and the Laughlin spectral gap](https://github.com/openai/math/tree/main/preprints/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026) 和 Qiang Gao 的 [Improving the lower bound on the Laughlin gap: An SDP search](https://arxiv.org/abs/2610.12700) 中的辅助平方结构，尤其是后者式 (2.2)–(2.7)。这些工作的费米球面结论不能直接应用。本文使用玻色交换符号，对环面上的局部全纯系数直接积分，并用剩余粒子的接触能控制无界占据数。下文不调用上述文献中的谱隙或比较定理。

## 1. 归一化与环面核

用 $z=(x+iy)/(\sqrt2\ell_B)$，$d\mu=d^2z/\pi$。格子 $\Lambda$ 的最短周期为 $P=\sqrt{\pi M}\ge10$，基本域为 $\Omega$。无下标的 $z$ 积分在基本域，所有面积积分都使用 $d\mu$。选全纯规范，单粒子截面为 $e^{-|z|^2/2}f(z)$。设 $b_z$ 为在此面积度量下的求值湮灭算子。任给 $n$ 粒子向量 $\psi$，记
$$
 H=\int b_z^{\dagger 2} b_z^2,\quad
 h=\langle H\rangle_\psi,\quad
 Q=\iint\|b_w^2 b_z^2\psi\|^2,\quad
 K(z,w)=[b_z,b_w^\dagger].
$$
这里 $Q$ 是数。接触项系数由 $d^2x=2\pi\ell_B^2d\mu$ 及有序对计数的 $1/2$ 得到。以下 $\xi=10^{-9}$，算子湮灭数超过粒子数时结果为零。

写 $b_{w+\lambda}=\chi_\lambda(w)b_w$，其中 $\chi_\lambda(w)$ 是常相位乘 $\exp((w\bar\lambda-\bar w\lambda)/2)$，满足磁平移的余循环条件。写此常相位为 $\alpha_\lambda$。对应的全纯部分满足
$$ f(w+\lambda)=\alpha_\lambda e^{w\bar\lambda+|\lambda|^2/2}f(w). $$
不同边界扭角只改变常相位。令
$$K_*(z,w)=\exp(z\bar w-|z|^2/2-|w|^2/2).$$
则
$$ K(z,w)=\sum_{\lambda\in\Lambda}K_*(z,w+\lambda)\chi_\lambda(w). $$
事实上该和按所需规则变换，第一变量去高斯后全纯，第二变量相应反全纯。对任一截面积分可展开到平面，平面核再生该截面。再生可在以 $z$ 为心的磁规范中先做圆周平均，截面模有界保证收敛。故为正交投影核。电荷加倍时相同结论用 $2K_*^2$ 和 $\chi^2$。特别地
$$ \kappa_z=K(z,z),\qquad |\kappa_z-1|\le\xi. $$

注意固定周期平移的相位与以固定 $z$ 为中心展开时的局部相位符号相反。定义局部算子 $a_j=a_j(z)$，对任意复 $u$ 用整函数恒等式
$$
 b_{z+u}=e^{(u\bar z-\bar u z)/2-|u|^2/2}
 \sum_{j\ge0}a_j(z)\frac{u^j}{\sqrt{j!}},\qquad
 B_p=\sum_{i=0}^p\sqrt{\binom pi/2^{p+1}}\ a_i a_{p-i}.
$$
特别 $B_0=b_z^2/\sqrt2$。我们只对 $0\le i,j\le6$ 使用
$$ \big|[a_i,a_j^\dagger]-\delta_{ij}\big|\le\xi. $$
在中心 $z$ 的局部规范中去掉高斯后，核的零格矢项变为 $e^{u\bar v}$。半径 1 的双圆盘上其余项各至多 $e\exp(-(|\lambda|-2)^2/2)$。对 $\lambda=Pm$，$m\ne0$，有 $(|\lambda|-2)^2/2\ge32|m|^2$。按最大范数为 $k$ 的格点有 $8k$ 个，故
$$ \sum_{m\in\mathbb Z^2\setminus\{0\}}e^{-a|m|^2}\le L(e^{-a}),\qquad L(t)=8t/(1-t)^2. $$
用 Cauchy 估计取系数，至多再乘 $\sqrt{i!j!}\le720$。由 $720e L(e^{-32})<\xi$ 得证，$i=j=0$ 包含对角界。高阶 $a_j$ 不必近似正交。

## 2. 质心展开与三个正量

本节下标 $n=2,3,4$ 表示湮灭的粒子数，与系统总粒子数无关。令 $F_n(z_1,\ldots,z_n)=e^{\sum |z_i|^2/2} b_{z_1}\cdots b_{z_n}\psi$，是取值于剩余粒子空间的对称全纯函数。用算术平均 $C$ 作质心，用实正交变换的其余坐标作相对坐标，归一化质心坐标为 $\sqrt n C$。下文所有多项式展开均用 $u^j/\sqrt{j!}$ 为基。

* $n=2$ 时取两点相等，所得系数记为 $f(C)$。
* $n=3$ 时取前两点相等，唯一剩下的相对坐标为 $R=(z_1+z_2-2z_3)/\sqrt6$。写 $F_3=\sum_m f_m(C) R^m/\sqrt{m!}$。
* $n=4$ 时也取前两点相等，令 $R=(z_1+z_2-z_3-z_4)/2$，$L=(z_3-z_4)/\sqrt2$。写
$$F_4=\sum_{D\ge0}\sum_{r=0,2,\ldots\le D} f_{Dr}(C)
 \frac{R^{D-r}L^r}{\sqrt{(D-r)!r!}}.$$

记 $\langle u,v\rangle_n=\int e^{-n|C|^2}\langle u(C),v(C)\rangle d\mu(C)$，内积第一变量反线性。定义
$$ h=\|f\|_2^2,\quad X_m=\|f_m\|_3^2,\qquad
 (Z_D)_{rs}=\tfrac12\langle f_{Dr},f_{Ds}\rangle_4. $$
$X_1=0$，因为在全重合点的各偏导数相同，沿相对方向的一阶导数为零。矩阵 $Z_D$ 半正定。这里的 $1/2$ 将在四体项中出现两次，需保留。

**质心积分规则。** 任一上述相对系数 $u$ 满足 $u(C+\lambda)=\alpha_\lambda^n e^{nC\bar\lambda+n|\lambda|^2/2}u(C)$，因共同平移时全纯乘子只依赖质心。把
$$ e^{-n|z|^2/2-\sqrt n\bar z v}u(z+v/\sqrt n) $$
展开为 $\sum_b u_b(z)v^b/\sqrt{b!}$。任意两个系数函数 $u,w$ 满足
$$\int \langle u_b(z),w_c(z)\rangle=\delta_{bc}\langle u,w\rangle_n.$$
确实，两母函数取同一个 $v$ 后的内积积分是 $e^{|v|^2}\langle u,w\rangle_n$，由平移周期函数的积分不变性得到。比较 $\bar v^b v^c$ 即可。局部变量的规范因子只含质心，故可先展开相对坐标再使用本规则。特别 $2\int\|B_p\psi\|^2=h$ 对每个 $p$ 精确成立。

## 3. 直接计算平方

正规排序给出
$$
 \langle H^2\rangle=Q+
 4\iint K(z,w)\langle b_w b_z^2\psi,b_z b_w^2\psi\rangle
 +2\iint K(z,w)^2\langle b_z^2\psi,b_w^2\psi\rangle.
$$
最后一项与 $h$ 相差不超过 $\xi h$。展开核平方，格矢相同的部分正好是加倍电荷投影核，作用于 $b_w^2\psi$ 为恒等。不同格矢部分的绝对值行积分至多
$2\sum_{\nu\ne0}\int_{\mathbb C} e^{-(|v|^2+|v+\nu|^2)/2}d\mu(v)\le 2 L(e^{-25})<\xi$，列积分同样，故用 Schur 估计即可。

中间项用单个核展开，因内积在 $w\mapsto w+\lambda$ 下获得 $\chi_\lambda(w)$，可精确展开到 $w\in\mathbb C$ 并换成 $K_*$。令 $d=w-z,C=z+d/3$。交换两簇前后质心分别是 $C,C+d/3$，相对变量是 $R=-\sqrt{2/3}d,-R$。把 $F_3$ 视为 $F_3(C,R)$。核的相位为 $\exp((C\bar d-\bar C d)/2)$，两组三体高斯给出 $\exp(-3(|C|^2+|C+d/3|^2)/2-2|d|^2/3)$。再乘核的模 $e^{-|d|^2/2}$ 得到
$$4\int_{\mathbb C} e^{-4|d|^2/3}\int_\Omega
 e^{-3|C|^2-\bar C d}
 \langle F_3(C,R),F_3(C+d/3,-R)\rangle\,d\mu(C)d\mu(d).$$
固定 $d$ 时内层被积函数周期，故可把平移后的基本域换回 $\Omega$。对具有相同边界乘子的任意两个电荷三全纯部分 $u,w$，
$$\int e^{-3|C|^2-3\bar C a}\langle u(C),w(C+a)\rangle=\langle u,w\rangle_3.$$
左侧关于 $a$ 全纯，其 $a$ 导数等于被积函数的 $\partial_C$ 导数的积分，而被积函数对 $C$ 周期。取 $a=d/3$，把质心平移消去，再对 $d$ 做角平均。对每个 $m$，径向因子为 $4(-2/3)^m\int_0^\infty e^{-4x/3}x^m dx/m!=3(-1/2)^m$。所以
$$\boxed{\langle H^2\rangle\ge(1-\xi)h+3\sum_{m\ge0}(-1/2)^mX_m+Q.}\tag{1}$$
积分换序可由同样高斯下的正项级数控制。固定磁通与粒子数时 $\|F_3(C,R)\|^2e^{-3|C|^2-|R|^2}$ 有界，而 $|R|^2=2|d|^2/3$。角平均后绝对值级数可积。

对 $Q$，只积分 $w=z+d,\ |d|<P/2$，此圆盘在环面上单射。此时 $C=z+d/2,R=-d,L=0$。用质心周期性、角平均，舍弃高阶正项得
$$ Q\ge 2\sum_{D=0}^{15}(Z_D)_{00}\int_0^{P^2/4} e^{-x}\frac{x^D}{D!}dx
 \ge 1.954\sum_{D=0}^{15}(Z_D)_{00}.\tag{2}$$
这里 $P^2/4\ge25$，积分尾至多 $e^{-25}\sum_{k=0}^{15}25^k/k!<0.023$。对于 (1) 中的展开没有使用此截断。

## 4. 辅助平方的矩阵公式

对于 $b=1,2$，定义 $s_b(m,T,p)$ 为
$$
 \frac{(X-\sqrt b Y)^m(\sqrt b X+Y)^{T-m}}
 {(1+b)^{T/2}\sqrt{m!(T-m)!}}
$$
在基 $X^pY^{T-p}/\sqrt{p!(T-p)!}$ 上的系数，非法指标取零。固定 $T$ 得到实正交矩阵，因为正交变换保留 Bargmann 高斯内积。写 $s=s_2$，并定义
$$ S_r(D;p,j,k)=\sqrt2\ s_1(r,j+k,j)\ s_1(D-r,p+j+k-r,p). $$
若 $r>j+k$ 直接置零。这里与上一节的 $R,L$ 使用相同符号方向。

对任意局部算子 $U,V$ 用 $[U,V]_\psi=2\int\langle U(z)\psi,V(z)\psi\rangle$ 表示积分内积。由第 2 节质心积分规则，
$$
 [a_j B_p,a_l B_q]_\psi=\sum_{m=0}^T s(m,T,p)s(m,T,q)X_m,\quad T=p+j=q+l,\tag{3}
$$
$$
 [a_j a_k B_p,a_l a_i B_q]_\psi=
 \sum_{D=0}^{T'}\sum_{r,s'} S_r(D;p,j,k) S_{s'}(D;q,l,i)(Z_D)_{rs'},
 \qquad T'=p+j+k=q+l+i.\tag{4}
$$
为检查系数，令前两点局部位移都是 $u/\sqrt2$。去局部规范与高斯后的乘积在 $u$ 的归一化基上的系数为 $\sqrt2 B_p$。三体时把 $u$ 与第三点位移作 $b=2$ 的旋转。四体时先把最后两点位移用 $b=1$ 分解为差与和，再把 $u$ 与归一化的和用 $b=1$ 旋转。质心阶数不同的项积分为零，相同则内积保持。因此 (4) 中两次 $\sqrt2$ 与 $Z_D$ 的 $1/2$ 相消。

对 $t=0,1,2,3$ 取指标
$$ I_t=\{x=(p,j,i):0\le p\le3,\ 0\le j\le6,\ i=p+j-t,\ 0\le i\le6\}. $$
另设首指标 $*$。令 $U_*=B_t$，$U_x=a_i^\dagger a_j B_p$。取下一节给出的实对称正定矩阵 $A^t$。令
$$\mathcal A=\sum_t\sum_{x,y\in\{*\}\cup I_t} A^t_{xy}[U_x,U_y]_\psi\ge0.$$
记 $x=(p,j,i),y=(q,l,k)$，求和中两者均属同一个 $I_t$，下式 $T=p+j$。定义
$$
 \eta=\sum_t A^t_{**},\quad
 e_m=\sum_t\left(2\sum_x A^t_{*x}s(m,T,t)s(m,T,p)
 +\sum_{x,y:i=k} A^t_{xy}s(m,T,p)s(m,T,q)\right),
$$
$$
 (E_D)_{rs'}=\sum_t\sum_{x,y} A^t_{xy} S_r(D;p,j,k)S_{s'}(D;q,l,i).
$$
这些实矩阵对称。由 $a_i a_k^\dagger=a_k^\dagger a_i+[a_i,a_k^\dagger]$，未收缩部分正好是 (4) 的排列，交换符号为正。收缩部分用 (3)。记 $Y=\sum_{m\ge0}(15/11)(8/11)^m X_m$，第 6 节将证明其有限。因为 $p+j\le9$，由 (3) 及正交性，
$$[a_jB_p,a_jB_p]_\psi\le \sum_{m=0}^{9}X_m\le (11/15)(11/8)^9Y<13Y\quad(Y>0).$$
$Y=0$ 时同一上界取非严格不等号。交换子误差乘上这两份向量，Cauchy 不等式给出每对指标至多 $13\xi Y$。第 5 节的矩阵阶数至多 25，总迹小于 7，故 $\sum_{t,x,y}|A^t_{xy}|\le25\cdot7$，这里用了正定矩阵的 $|A_{xy}|\le(A_{xx}+A_{yy})/2$。于是
$$
 0\le\mathcal A=\eta h+\sum_{m=0}^9 e_m X_m+
 \sum_{D=0}^{15}\operatorname{Tr}(E_D Z_D)+\mathcal E,\qquad
 |\mathcal E|\le 10^{-5}Y.\tag{5}
$$
这一步去掉了利用单个湮灭算子范数时出现的总粒子数。特别地，无需用 $n$ 与磁通的关系控制误差。

## 5. 有限代数证书

令 $q_0=4/5,\ \delta=3/50,\ \epsilon=12/10^6$，$J_{rs}=\mathbf{1}_{r=s=0}$。令 $\mathcal V_D$ 为以下多项式族对四个变量完全对称化后的系数矩阵的行空间，列由偶数 $r\le D$ 标记，行由单项式标记，
$$
 \frac{[(x_1+x_2-x_3-x_4)/2]^{D-r}[(x_3-x_4)/\sqrt2]^r}
 {\sqrt{(D-r)!r!}}.
$$
有 $\operatorname{Ran} Z_D\subset\mathcal V_D\otimes\mathbb C$。事实上，固定 $C$，将未取前两点相等的 $F_4$ 在质心附近按四个局部位移展开。其 $D$ 次齐次部分完全对称。取它与上述未对称化的基多项式的 Bargmann 内积，抽出质心次数和第一对差坐标次数均为零的系数 $f_{Dr}(C)$。由于对称性可先对基多项式作对称化。该空间由实向量张成，复化后在共轭下封闭。故取 Gram 矩阵仍得到所需包含关系。

**有限命题。** 取 `torus_audit.py` 末尾 `DATA` 的四个下三角表，按 $*$ 在前、$(p,j)$ 字典序在后的顺序对称补全，除以 $10^{14}$ 得 $M^t$。设
$$u_*=1,\qquad u_x=2^{p-t}p!j!i!/t!,\qquad A^t_{xy}=\sqrt{u_xu_y}M^t_{xy}.$$
则 $A^t\succ0$，$\sum_t\operatorname{Tr} A^t=4061329718046203/600000000000000<7$，$\eta=0.53255151323273<0.533$，并有
$$
 e_m\le 3(-1/2)^m+\delta\frac3{3-q_0}
 \left(\frac{2q_0}{3-q_0}\right)^m\quad (m\ne1),\tag{6}
$$
$$
 E_D\le 1.87 J+\epsilon I\quad(\mathcal V_D),\qquad 0\le D\le15.\tag{7}
$$
约定 $m>9$ 时 $e_m=0$。只需查至 $m=11$，因为偶数右端为正，往后奇数的正项比负项绝对值衰减更慢。

**第一种核查方法。** 原稿的 `verify_gap.py` 使用同一份整数表。程序的 `coeff` 直接按二项式展开 $s_b$，用一对有理数 $(a,b')$ 表示 $a\sqrt{b'}$。`four` 返回 $S_r/\sqrt{r!(D-r)!}$。令 $W_{rr}=1/\sqrt{r!(D-r)!}$，程序累加的是 $W E_D W$。所有应消去的根号都用整数平方根并回平方核查。`rows` 将指数排序、相同项相加，相当于按置换轨道取和。它使用多项式分子 $(x_1+x_2-x_3-x_4)^{D-r}(x_3-x_4)^r$ 乘 $2^{r/2}$，故得到的行空间乘 $W$ 正是 $\mathcal V_D$，公共倍数 $2^D$ 不影响行空间。再以有理数消元取行基 $B$，检查 $BW(1.87J+\epsilon I-E_D)WB^\top$ 的 Schur 主元严格为正。零维时条件为空。程序中的 `psd` 也用于检验四个 $M^t$。没有浮点容差或外部求解器依赖。四个矩阵阶数为 $23,25,25,23$，从 $D=0$ 到 $15$ 的行空间维数为
$$1,0,1,1,2,1,3,2,4,3,5,4,6,5,7,6.$$
**第二种核查方法。** 独立程序 `torus_audit.py` 用第 7.1 节所述的多项式代入和特征多项式方法，且将 (7) 的 $\epsilon$ 收紧至 $11/10^6$ 仍通过。正文保留原值。两种方法的输入表逐项相同，运行新程序无需原程序或数值优化器。

## 6. 两个对玻色占据数一致的估计

### 6.1 三体余量

令 $Y_j=[a_j B_0,a_j B_0]_\psi$。由 (3) 在 $p=0$ 的情形，
$$
 Y_j=\sum_{m\le j}\binom jm\frac{2^m}{3^j}X_m,\qquad
 Y:=\sum_{j\ge0}q_0^jY_j
 =\sum_{m\ge0}\frac3{3-q_0}\left(\frac{2q_0}{3-q_0}\right)^m X_m.
$$
所有项非负。对 $b_{z+d}$ 的局部展开做角平均并积分，得
$$Y=\frac1{q_0}\int_\Omega\int_{\mathbb C} e^{-(1/q_0-1)|d|^2}
 \|b_{z+d} b_z^2\psi\|^2 d\mu(d)d\mu(z).$$
设 $n_w=b_w^\dagger b_w$，$P_w=b_w^{\dagger2}b_w^2$。由于 $n_w/\kappa_w$ 是单个标准模式的占据数，整数不等式 $n\le 1+n(n-1)/2$ 给出
$$ n_w\le\kappa_w+P_w/(2\kappa_w).\tag{8}$$
在任意紧盘内局部全纯展开一致收敛，先做角平均，再对非负项单调取极限，故前面的积分恒等式无需事先假定 $Y$ 有限。右侧常数项对高斯积分给出 $1/(1-q_0)$ 倍。把高斯折回最近格点基本域 $[-P/2,P/2]^2$。其中 $|d+Pm|\ge P|m|/2$ 对 $m\ne0$ 成立，故高斯的周期和上界为 $1+L(e^{-25/4})$。由 (8) 得
$$ Y\le 5(1+\xi)h+\frac{5(1+L(e^{-25/4}))}{8(1-\xi)}Q
 \le \boxed{5.001h+0.635Q.}\tag{9}$$

### 6.2 四体余量

令 $Y_{jk}=[a_j a_k B_0,a_j a_k B_0]_\psi$。固定 $n=j+k$，由 (4) 和 $s_1$ 的正交性，
$$\sum_{j+k=n}Y_{jk}=2\sum_{D\le n}\sum_{0\le r\le D,\,2\mid r}
 \binom{n-r}{D-r}2^{-(n-r)}(Z_D)_{rr}.$$
对 $d\ge0$ 有 $\sum_{l=d}^{2d}\binom ld 2^{-l}=1$。左侧的一半是公平抛币前 $2d+1$ 次中至少出现 $d+1$ 次正面的概率，按第 $d+1$ 次正面的位置分解即可。因 $2D-r\le30$，所以
$$ 2\sum_{D\le15}\operatorname{Tr} Z_D\le\sum_{j+k\le30}Y_{jk}.\tag{10}$$

取 $R_0=48$。固定 $z$，在 $|d|^2\le R_0$ 积分，此盘允许在环面上重叠。因 $2\sqrt{48}<2P$，每个坐标最多有两个原像，每个点至多被覆盖四次。记
$$ W_z=\int_{|d|^2\le R_0} n_{z+d}\,d\mu(d)
 =\sum_{j\ge0}w_j a_j^\dagger a_j,\quad
 w_j=\int_0^{R_0} e^{-x}x^j/j!\,dx.$$
$j\le30$ 时 $w_j=\Pr(\mathrm{Pois}(48)>j)\ge1-48/18^2>4/5$。在任一剩余粒子向量 $\phi$ 上，
$$
 (4/5)^2\sum_{j+k\le30}\|a_j a_k\phi\|^2
 \le\sum_{j,k} w_jw_k\|a_j a_k\phi\|^2\le\|W_z\phi\|^2.
$$
后一不等式来自正规排序，收缩项是正的单粒子算子平方的二次量子化。更具体地，先对有限和将 $W_z=d\Gamma(T)$ 对角化，则正规序部分是 $W_z^2-d\Gamma(T^2)$，再取极限。逐盘 Parseval 保证单粒子空间上级数逐二次型收敛，因该空间有限维亦按范数收敛。左侧的平方范数和按非负项单调收敛。无需假定所有 $a_j$ 正交。

由向量值 Cauchy 不等式，
$$\|W_z\phi\|^2\le R_0\int_{|d|^2\le R_0}
 \langle\phi,(P_{z+d}+\kappa_{z+d}n_{z+d})\phi\rangle d\mu(d)
 \le R_0\left(6\langle\phi,H\phi\rangle+(1+\xi)^2R_0\|\phi\|^2\right).$$
用到了 $n_w^2=P_w+\kappa_w n_w\le\tfrac32 P_w+\kappa_w^2$。对 $P_w$ 的积分至多为四倍环面积分，常数项直接按原圆盘面积 $R_0$ 计算。此处 $H$ 也表示同一环面上剩余粒子的接触算子。取 $\phi=b_z^2\psi$ 对 $z$ 积分，结合 (10)，得到
$$\boxed{\sum_{D\le15}\operatorname{Tr} Z_D
 \le 1801h+225 Q.}\tag{11}$$

## 7. 合并与统一谱隙

由 (1)、(5)–(7)、$X_1=0$ 和 $\mathcal A\ge0$，再用 (2) 控制 $J$ 部分，得到
$$\langle H^2\rangle\ge(1-\xi-0.533)h+
 (1-1.87/1.954)Q-0.06001Y-0.000012\sum_{D\le15}\operatorname{Tr} Z_D.$$
代入 (9)、(11)，$h$ 与 $Q$ 的系数分别至少为
$$1-10^{-9}-0.533-0.06001\cdot5.001-0.000012\cdot1801=0.145277989,$$
$$1-1.87/1.954-0.06001\cdot0.635-0.000012\cdot225>0.00218.$$
所以
$$ \boxed{\langle H^2\rangle\ge0.145h+0.002 Q.} $$
当 $n=0,1$ 时两侧均为零。$n=2$ 时 $Y=Q=0$，$n=3$ 时 $Q=0$，不需要额外假设。对任意正本征值代入本征向量即得结论。

回到 $M=2N$，$n=N$。任何非零单粒子轨道的归一化乘积态有正接触能，故每个小系统的正谱非空。有限维性给出
$$\boxed{c=\min\left\{\frac{0.145}{4\pi},\min_{2\le n<16}\frac{\ell_B^2\Delta_n}{g}\right\}>0.}$$
不同边界扭角也不改变谱。将单粒子截面同时作 $f_{\rm phys}(z)\mapsto e^{(z\bar a-\bar z a)/2} f_{\rm phys}(z-a)$，两个周期的乘子分别多出 $e^{\lambda\bar a-\bar\lambda a}$。因两基本周期实线性无关，改变 $a$ 可遍历两个扭角。该变换酉且所有粒子共同平移保持接触能。

### 复核记录

对初稿作了六路复查。其中一路只收到 LLL 规范和算子定义，从头推导三体单收缩项。它对周期函数复化后的积分路径作平移，也得到式 (1) 的 $3(-1/2)^m$。另外的复算分别用初等对称多项式及幂和多项式描述四体空间。三体证书在 $0\le m\le11$ 中去掉 $m=1$，最小余量在 $m=9$，大于 $0.00049$。该数值下界只针对被检查的有限范围。

增补的 `raw_check.py` 用 Landau 轨道检验式 (3)、(4)，它需要 NumPy。测试态为四粒子、五个凝聚态的复叠加，两个边界扭角均非零。一侧直接积分局部轨道乘积的内积，另一侧先在固定质心提取相对系数，再重建矩阵。磁通 $M=8$ 时，四体最大绝对偏差从 $32^2$ 网格的约 $2.2\times10^{-8}$ 降到 $52^2$ 网格的约 $2.2\times10^{-16}$。$M=32$ 时 $96^2$ 网格上两条公式的最大偏差都低于 $10^{-14}$。数字随浮点环境略有变化。$M=8$ 只用于检验精确恒等式，测试不参与谱隙下界的证明。

这些复算由同一模型体系完成，存在共同遗漏的可能。尚需外部核查的重点是式 (1)、(3)–(5) 的连续算子推导和有限命题之间的对应。

### 7.1 用独立程序复核有限命题

运行 `python -I -S torus_audit.py`。程序只需标准库。第一套程序先旋转坐标并用 Schur 主元验证正性，第二套程序从以下不同的表示直接计算。

**覆盖四体空间。** 固定质心，将前两个坐标设为相等。四个中心化坐标乘以 4 后是 $(h',h',-h'+v,-h'-v)$，其中 $h'=2R,v=2\sqrt2L$。基本对称多项式为
$$e_1=0,\quad e_2=-2h'^2-v^2,\quad e_3=-2h'v^2,\quad e_4=h'^4-h'^2v^2.$$
由对称多项式基本定理，取 $2a+3b+4c=D$ 的一切 $e_2^ae_3^be_4^c$ 就得到允许空间的一组生成元。若其中普通单项式 $h'^{D-r}v^r$ 的系数是 $B_r$，则相对坐标的归一化向量分量为 $B_r2^{D+r/2}\sqrt{(D-r)!r!}$。这也直接给出第 5 节行空间的另一种描述，因为投影与限制是互为伴随的映射。

**直接提取系数。** 三体局部位移用 $(u,u,y)$，则 $R=\sqrt{2/3}(u-y)$，归一化质心为 $(2u+y)/\sqrt3$。四体用 $(u,u,y,z)$，则 $h'=2u-y-z,v=2(y-z)$，归一化质心为 $(2u+y+z)/2$。直接做整数多项式乘法。记 $x=(p,j,i)$，$T=p+j$。三体 $s(m,T,p)\sqrt{u_x}$ 为
$$p!j!\sqrt{\frac{i!2^m}{t!2^t3^T m!(T-m)!}}\ [u^p y^j](u-y)^m(2u+y)^{T-m}.$$
含首指标的交叉项取 $[u^t y^i]$，同时把根号外的 $p!j!$ 换成 $t!$。对四体生成多项式 $B(h',v)$，令 $c=p+j+k-D$。将 $S_r\sqrt{u_x}$ 对前述归一化向量求和，结果为
$$p!j!\sqrt{\frac{2i!k!}{2^tt!4^c c!}}\ [u^p y^j z^k]B(2u-y-z,2(y-z))(2u+y+z)^c.$$
右侧配对的因子把 $i,k$ 对调，根号成对消去。这样无需原程序的旋转系数函数或置换轨道枚举。

**正性。** 对有理实对称矩阵 $A$ 清分母，用 Newton 恒等式从 $\operatorname{Tr}(A^k)$ 得到 $\det(xI+A)$ 的全部系数。各系数非负等价于 $A\ge0$，因为一旦有负特征值，此多项式便有正实根。尾端零系数给出零特征值重数。对生成元有线性关系的情形，检查拉回矩阵与生成元 Gram 矩阵同秩，核包含关系保证在像上严格正定。

**常数。** 独立程序使用 $163/60<e<3$、$(163/60)^{25}>512^4$ 检查指数尾界及合并算术。两个程序都没有自动验证再生核、积分与正规排序的数学推导。该部分需结合第 1–6 节人工检查。

## 附录 A. 不用谱隙去掉密度分子估计的对数损失

本节取 $N\ge2$，记 $H_N=H_{N,2N}^{\rm phys}$。另用原题允许的 $\dim\ker H_N=2$。动量以 $\ell_B^{-1}$ 为单位，$M=2N$，$p_m=\sqrt{2\pi/M}\,m$，$m\in\mathbb Z^2$。令 $t_m$ 为导引中心 Weyl 算子，$\rho_m=\sum_j t_m^{(j)}$，$s_m=N^{-1}\omega(\rho_{-m}\rho_m)$，$c_m=s_m-1$，$\omega$ 为基态等权混合。$c_m$ 在模 $M$ 意义下周期，因为 $t_{m+Mn}$ 与 $t_m$ 只差标量相位。

对两个粒子记 $U_m=t_{-m}\otimes t_m$。模 $M$ 取代表元时，单粒子 Weyl 矩阵除单位元外迹均为零，由与两个生成元的共轭关系即得，因此构成正交矩阵基。交换算子等于 $M^{-1}\sum_{n\bmod M}U_n$，可在矩阵单位基验证后作酉换基。因玻色对称性，$c_m=(N-1)\omega(U_m)$ 中可在 $U_m$ 右边乘交换算子。两份 Weyl 相位相乘，给出
$$c_m=M^{-1}\sum_{n\bmod M}e^{\pm 2\pi i m\times n/M} c_n.$$
乘 $e^{-a|p_m|^2}$ 并作二维 Poisson 求和，旋转正方格后得到
$$\sum_m e^{-a|p_m|^2}c_m=\frac1{2a}\sum_m e^{-|p_m|^2/(4a)}c_m.\tag{12}$$
取 $a=1/4$，用 $s_m\ge0$ 和零接触能恒等式 $\sum_m e^{-|p_m|^2/2}s_m=\sum_m e^{-|p_m|^2/2}=O(N)$ 即得
$$\sum_m e^{-|p_m|^2/4}s_m=O(N).$$
此推导对任意玻色零模都成立。对 $k=(\sqrt{\pi/N},0)$，令 $v_p=e^{-|p|^2/2}$。由二阶中值估计与 $|\sin x|\le |x|$，
$$\sin^2(p\times k/2)|v_{p+k}+v_{p-k}-2v_p|
 \le C |k|^4 e^{-|p|^2/4}.$$
由单粒子 LLL 形状因子 $P_{\rm LLL}e^{ipx}P_{\rm LLL}=e^{-|p|^2/4}t_p$，投影接触作用为 $H_N=(g/(2A_N))\sum_p v_p(\rho_{-p}\rho_p-N)$，其中 $A_N=4\pi N\ell_B^2$。用 $[\rho_p,\rho_k]=\pm 2i\sin(p\times k/2)\rho_{p+k}$ 两次，移求和指标，得到
$$ f_N(k)=\frac{1}{2N}\omega([\rho_{-k},[H_N,\rho_k]])
 =\frac g{A_N}\sum_p s_p\sin^2(p\times k/2)(v_{p+k}+v_{p-k}-2v_p)
 \le C\frac g{\ell_B^2}N^{-2}.$$
这里最后一步独立于第 1–7 节。

现在使用第 7 节的谱隙结论。两共同基本磁平移在二维基态空间反对易，故不可约，其平方均为标量。沿相应方向的一次平移使最低密度模式获得 $e^{\pm i\pi/N}$，平方相位非一，故基态间矩阵元为零。于是 $\Delta_N s_N(k)\le f_N(k)$，从而 $s_N(k)=O(N^{-2})$。令 $V_N$ 为最低动量位置密度的模平方期望。位置密度平方的对角项保持不变，非对角项有两份单粒子形状因子，故
$$ V_N=N(1-e^{-\pi/(2N)})+Ne^{-\pi/(2N)}s_N(k)
 =\frac\pi2+O(N^{-1}). $$
没有从中推出 $V_N-\pi/2=o(N^{-1})$。

## 附录 B. 三点组合与热核极限

单位环面用 $y$ 表示位置，复坐标记为 $\zeta$，$G=-\log|\vartheta_1(\zeta\mid i)|+\pi(\Im\zeta)^2+\mathrm{const}$。由 theta 函数准周期和单零点可验 $-\Delta G=2\pi(\delta-1)$。Laughlin 波函数在 Landau 规范的模平方中，高斯是 $\exp(-4\pi N\sum_i(\Im\zeta_i)^2)$，每个相对 theta 因子取四次模。利用 $\sum_{i<j}(v_i-v_j)^2=N\sum_i v_i^2-(\sum_i v_i)^2$，只剩质心权乘 $e^{-4\sum_{i<j}G}$。质心权由两份质心 theta 截面的模平方与对应高斯给出，是周期函数。共同平移平均使它对平移不变观测量抵消。

记 $n_m=\sum_j e^{2\pi i m\cdot y_j}$，$e=(1,0)$，$z=n_e,u=n_{2e},T=|z|^2$，$\alpha=2/\pi$。直接微分 $v_j^x=\Im(ze^{-2\pi i y_j^x})/(\pi N),v_j^y=0$ 对应的方向导数 $D$ 得
$$Dn_m=\frac{m_x}{N}(z n_{m-e}-\bar z n_{m+e}),\quad
 DT=2T-2\Re(u\bar z^2)/N,\quad \operatorname{div} v=2-2T/N.$$
先把去掉 $0,\pm e$ 的剩余能量写成
$$ E_{\rm rem,s}=\frac1\pi\sum_{m\ne0,\pm e}\frac{e^{-4\pi^2s|m|^2}}{|m|^2}(|n_m|^2-N).$$
令 $a_s(m)$ 为上式权重去掉 $1/\pi$ 再乘 $m_x$，删除处为零。微分后对第二份求和换 $m\mapsto-m$，再以 $m\mapsto e-m$ 配对，就得到
$$ D E_{\rm rem,s}=\frac{2}{\pi N}\Re\sum_m A_s(m) z n_{m-e}n_{-m},\qquad A_s(m)=a_s(m)+a_s(e-m).$$
除特殊点外极限权为 $(m_y^2-m_x^2+m_x)/(|m|^2|m-e|^2)$。取期望使用未正则化的等离子体测度。对固定 $N$，$\nabla G\in L^1$，热核卷积在 $L^1$ 中收敛，原密度有界，故期望可取极限。等价地，每项可先扣除 $V_N$，因为 $\sum_m A_s(m)=0$。扣掉的是 $n_{m-e}n_{-m}$ 中同一粒子的贡献，其余各项来自光滑位置密度的非对角 Fourier 系数，对固定 $N$ 快速衰减。不需要交换 $N\to\infty$ 和 $s\downarrow0$ 的顺序。

对完整能量 $E_{\rm rem}+\alpha(T-N)$ 积分分部，令 $C_N(m)=\mathbb E[z n_{m-e}n_{-m}]$，得
$$ \lim_{s\downarrow0}\Re\sum_m A_s(m)C_N(m)-2\Re\mathbb E(u\bar z^2)
 =\pi N[1-(2/\pi+1/N)V_N]. $$
所以在第 1–7 节的证明成立时，附录 A 给出左端一致 $O(1)$，包括所求的单边下界。这一推论没有借用任何屏蔽假设。
