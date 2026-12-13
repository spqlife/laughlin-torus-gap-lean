# 正方形环面玻色 Laughlin 接触模型的统一谱隙
## 一份带有理数证书的候选证明

研究稿，未经独立同行核验。配套文件为 `verify_gap.py`，用 Python 3.9 或以上版本直接运行，无需第三方包。文中所有有限小数都是精确有理数。程序只负责第 5 节的有限代数命题，连续分析部分在文中给出。

**命题。** 设 $g>0$，磁通为 $2N$，边长为 $\sqrt{4\pi N}\ell_B$。记
$$H=\frac{4\pi\ell_B^2}{g}H_N.$$
在 $N$ 粒子玻色空间上，下述论证给出
$$H^2\ge (0.1384-o(1))H,\qquad N\to\infty.$$
特别地，第 7 节末给出 $N\ge100$ 时最小正本征值至少为 $g/(40\pi\ell_B^2)$ 的显式估计。有限多个小 $N$ 可由有限维性补入，本文不计算它们各自的谱隙。

**思路和来源。** 采用 OpenAI 的 [A Fock-space inequality and the Laughlin spectral gap](https://github.com/openai/math/tree/main/preprints/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026) 和 Qiang Gao 的 [Improving the lower bound on the Laughlin gap: An SDP search](https://arxiv.org/abs/2610.12700) 中的辅助平方结构，尤其是后者式 (2.2)–(2.7)。这些工作的费米球面结论不能直接应用。本文使用玻色交换符号，对环面上的局部全纯系数直接积分，并用剩余粒子的接触能控制无界占据数。下文不调用上述文献中的谱隙或比较定理。

## 1. 归一化与环面核

用 $z=(x+iy)/(\sqrt2\ell_B)$，$d\mu=d^2z/\pi$。格子 $\Lambda$ 的最短周期为 $P=\sqrt{2\pi N}$，基本域为 $\Omega$。无下标的 $z$ 积分在基本域，所有面积积分都使用 $d\mu$。选全纯规范，单粒子截面为 $e^{-|z|^2/2}f(z)$。设 $b_z$ 为在此面积度量下的求值湮灭算子。任给 $N$ 粒子向量 $\psi$，记
$$
 H=\int b_z^{\dagger 2} b_z^2,\quad
 h=\langle H\rangle_\psi,\quad
 Q=\iint\|b_w^2 b_z^2\psi\|^2,\quad
 K(z,w)=[b_z,b_w^\dagger].
$$
这里 $Q$ 是数。接触项系数由 $d^2x=2\pi\ell_B^2d\mu$ 及有序对计数的 $1/2$ 得到。所有 $o(1)$ 均与 $\psi$ 无关。

写 $b_{w+\lambda}=\chi_\lambda(w)b_w$，其中 $\chi_\lambda(w)$ 是常相位乘 $\exp((w\bar\lambda-\bar w\lambda)/2)$，满足磁平移的余循环条件。不同边界扭角只改变常相位。令
$$K_*(z,w)=\exp(z\bar w-|z|^2/2-|w|^2/2).$$
则
$$ K(z,w)=\sum_{\lambda\in\Lambda}K_*(z,w+\lambda)\chi_\lambda(w). $$
事实上该和按所需规则变换，第一变量去高斯后全纯，第二变量相应反全纯。对任一截面积分可展开到平面，平面核再生该截面。再生可在以 $z$ 为心的磁规范中先做圆周平均，截面模有界保证收敛。故为正交投影核。电荷加倍时相同结论用 $2K_*^2$ 和 $\chi^2$。特别地
$$ \kappa_z=K(z,z)=1+O(e^{-cN}). $$

注意固定周期平移的相位与以固定 $z$ 为中心展开时的局部相位符号相反。定义局部算子 $a_j=a_j(z)$，对任意复 $u$ 用整函数恒等式
$$
 b_{z+u}=e^{(u\bar z-\bar u z)/2-|u|^2/2}
 \sum_{j\ge0}a_j(z)\frac{u^j}{\sqrt{j!}},\qquad
 B_p=\sum_{i=0}^p\sqrt{\binom pi/2^{p+1}}\ a_i a_{p-i}.
$$
特别 $B_0=b_z^2/\sqrt2$。对任意固定有限阶，
$[a_i,a_j^\dagger]=\delta_{ij}+O(e^{-cN})$ 一致成立。在 $z$ 附近去掉上式的规范和高斯因子，核的零格矢项变为 $e^{u\bar v}$，其余项在固定半径双圆盘上一致指数小，再用 Cauchy 估计即得。因而固定阶 $a_j$ 在 $r$ 粒子扇区的范数至多 $C\sqrt r$。

## 2. 质心展开与三个正量

下文取 $N\ge100$。令 $F_n(z_1,\ldots,z_n)=e^{\sum |z_i|^2/2} b_{z_1}\cdots b_{z_n}\psi$，是取值于剩余粒子空间的对称全纯函数。用算术平均 $C$ 作质心，用实正交变换的其余坐标作相对坐标，归一化质心坐标为 $\sqrt n C$。下文所有多项式展开均用 $u^j/\sqrt{j!}$ 为基。

* $n=2$ 时取两点相等，所得系数记为 $f(C)$。
* $n=3$ 时取前两点相等，唯一剩下的相对坐标为 $R=(z_1+z_2-2z_3)/\sqrt6$。写 $F_3=\sum_m f_m(C) R^m/\sqrt{m!}$。
* $n=4$ 时也取前两点相等，令 $R=(z_1+z_2-z_3-z_4)/2$，$L=(z_3-z_4)/\sqrt2$。写
$$F_4=\sum_{D\ge0}\sum_{r=0,2,\ldots\le D} f_{Dr}(C)
 \frac{R^{D-r}L^r}{\sqrt{(D-r)!r!}}.$$

记 $\langle u,v\rangle_n=\int e^{-n|C|^2}\langle u(C),v(C)\rangle d\mu(C)$，内积第一变量反线性。定义
$$ h=\|f\|_2^2,\quad X_m=\|f_m\|_3^2,\qquad
 (Z_D)_{rs}=\tfrac12\langle f_{Dr},f_{Ds}\rangle_4. $$
$X_1=0$，因为在全重合点的各偏导数相同，沿相对方向的一阶导数为零。矩阵 $Z_D$ 半正定。这里的 $1/2$ 将在四体项中出现两次，需保留。

**质心积分规则。** 任一上述相对系数 $u$ 是电荷 $n$ 的全纯部分，因共同平移时全纯乘子只依赖质心。把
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
最后一项是 $(1+O(e^{-cN}))h$。展开核平方，格矢相同的部分正好是加倍电荷投影核，作用于 $b_w^2\psi$ 为恒等。不同格矢部分的绝对值行积分至多
$2\sum_{\nu\ne0}\int_{\mathbb C} e^{-(|v|^2+|v+\nu|^2)/2}d\mu(v)=O(e^{-cN})$，列积分同样，故用 Schur 估计即可。

中间项用单个核展开，因内积在 $w\mapsto w+\lambda$ 下获得 $\chi_\lambda(w)$，可精确展开到 $w\in\mathbb C$ 并换成 $K_*$。令 $d=w-z,C=z+d/3$。交换两簇前后质心分别是 $C,C+d/3$，相对变量是 $R=-\sqrt{2/3}d,-R$。把 $F_3$ 视为 $F_3(C,R)$。核的相位为 $\exp((C\bar d-\bar C d)/2)$，两组三体高斯给出 $\exp(-3(|C|^2+|C+d/3|^2)/2-2|d|^2/3)$。再乘核的模 $e^{-|d|^2/2}$ 得到
$$4\int_{\mathbb C} e^{-4|d|^2/3}\int_\Omega
 e^{-3|C|^2-\bar C d}
 \langle F_3(C,R),F_3(C+d/3,-R)\rangle\,d\mu(C)d\mu(d).$$
固定 $d$ 时内层被积函数周期，故可把平移后的基本域换回 $\Omega$。对电荷三的任意全纯部分 $u,w$，
$$\int e^{-3|C|^2-3\bar C a}\langle u(C),w(C+a)\rangle=\langle u,w\rangle_3.$$
左侧关于 $a$ 全纯，其 $a$ 导数等于被积函数的 $\partial_C$ 导数的积分，而被积函数对 $C$ 周期。取 $a=d/3$，把质心平移消去，再对 $d$ 做角平均。对每个 $m$，径向因子为 $4(-2/3)^m\int_0^\infty e^{-4x/3}x^m dx/m!=3(-1/2)^m$。所以
$$\boxed{\langle H^2\rangle=(1+O(e^{-cN}))h+3\sum_{m\ge0}(-1/2)^mX_m+Q.}\tag{1}$$
积分换序可由同样高斯下的正项级数控制。固定 $N$ 时 $\|F_3(C,R)\|^2e^{-3|C|^2-|R|^2}$ 有界，而 $|R|^2=2|d|^2/3$。角平均后绝对值级数可积。

对 $Q$，只积分 $w=z+d,\ |d|<P/3$，此圆盘在环面上单射。此时 $C=z+d/2,R=-d,L=0$。用质心周期性、角平均、舍弃高阶正项即得
$$Q\ge 2\sum_{D=0}^{15}(Z_D)_{00}\int_0^{P^2/9}e^{-x}\frac{x^D}{D!}dx
 \ge (2-o(1))\sum_{D=0}^{15}(Z_D)_{00}.\tag{2}$$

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
这些实矩阵对称。由 $a_i a_k^\dagger=a_k^\dagger a_i+[a_i,a_k^\dagger]$，未收缩部分正好是 (4) 的排列，交换符号为正。收缩部分用 (3)。交换子中的指数小误差乘 $[a_jB_p,a_jB_p]_\psi\le CNh$ 仍是 $o(1)h$。于是
$$
 0\le\mathcal A=\eta h+\sum_{m=0}^9 e_m X_m+
 \sum_{D=0}^{15}\operatorname{Tr}(E_D Z_D)+o(1)h.\tag{5}
$$

## 5. 有限代数证书

令 $q_0=4/5,\ \delta=3/50,\ \epsilon=12/10^6$，$J_{rs}=\mathbf1_{r=s=0}$。令 $\mathcal V_D$ 为以下多项式族对四个变量完全对称化后的系数矩阵的行空间，列由偶数 $r\le D$ 标记，行由单项式标记，
$$
 \frac{[(x_1+x_2-x_3-x_4)/2]^{D-r}[(x_3-x_4)/\sqrt2]^r}
 {\sqrt{(D-r)!r!}}.
$$
有 $\operatorname{Ran} Z_D\subset\mathcal V_D\otimes\mathbb C$。事实上，固定 $C$，将未取前两点相等的 $F_4$ 在质心附近按四个局部位移展开。其 $D$ 次齐次部分完全对称。取它与上述未对称化的基多项式的 Bargmann 内积，抽出质心次数和第一对差坐标次数均为零的系数 $f_{Dr}(C)$。由于对称性可先对基多项式作对称化。这证明了所需包含关系，也解释了为何只需在该行空间检查二次型。

**有限命题。** 取 `verify_gap.py` 末尾 `DATA` 的四个下三角表，按 $*$ 在前、$(p,j)$ 字典序在后的顺序对称补全，除以 $10^{14}$ 得 $M^t$。设
$$u_*=1,\qquad u_x=2^{p-t}p!j!i!/t!,\qquad A^t_{xy}=\sqrt{u_xu_y}M^t_{xy}.$$
则 $A^t\succ0$，$\eta=0.53255151323273<0.54$，并有
$$
 e_m\le 3(-1/2)^m+\delta\frac3{3-q_0}
 \left(\frac{2q_0}{3-q_0}\right)^m\quad (m\ne1),\tag{6}
$$
$$
 E_D\le 1.87 J+\epsilon I\quad(\mathcal V_D),\qquad 0\le D\le15.\tag{7}
$$
约定 $m>9$ 时 $e_m=0$。只需查至 $m=11$，因为偶数右端为正，往后奇数的正项比负项绝对值衰减更慢。

**核查方法。** 程序的 `coeff` 直接按二项式展开 $s_b$，用一对有理数 $(a,b')$ 表示 $a\sqrt{b'}$。`four` 返回 $S_r/\sqrt{r!(D-r)!}$。令 $W_{rr}=1/\sqrt{r!(D-r)!}$，程序累加的是 $W E_D W$。所有应消去的根号都用整数平方根并回平方核查。`rows` 将指数排序、相同项相加，相当于按置换轨道取和。它使用多项式分子 $(x_1+x_2-x_3-x_4)^{D-r}(x_3-x_4)^r$ 乘 $2^{r/2}$，故得到的行空间乘 $W$ 正是 $\mathcal V_D$，公共倍数 $2^D$ 不影响行空间。再以有理数消元取行基 $B$，检查 $BW(1.87J+\epsilon I-E_D)WB^\top$ 的 Schur 主元严格为正。零维时条件为空。程序中的 `psd` 也用于检验四个 $M^t$。没有浮点容差或外部求解器依赖。四个矩阵阶数为 $23,25,25,23$，从 $D=0$ 到 $15$ 的行空间维数为
$$1,0,1,1,2,1,3,2,4,3,5,4,6,5,7,6.$$
这是一个计算机辅助证明步骤，证书数据随程序给出。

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
右侧常数项对高斯积分给出 $1/(1-q_0)$ 倍。高斯折回环面后其周期和的上确界至多 $1+O(e^{-cN})$，因为在最近格点基本域中其余格点距离至少 $P/2$，高斯尾可求和。因此
$$\boxed{Y\le (5+o(1))h+(5/8+o(1))Q.}\tag{9}$$

### 6.2 四体余量

令 $Y_{jk}=[a_j a_k B_0,a_j a_k B_0]_\psi$。固定 $n=j+k$，由 (4) 和 $s_1$ 的正交性，
$$\sum_{j+k=n}Y_{jk}=2\sum_{D\le n}\sum_{0\le r\le D,\,2\mid r}
 \binom{n-r}{D-r}2^{-(n-r)}(Z_D)_{rr}.$$
对 $d\ge0$ 有 $\sum_{l=d}^{2d}\binom ld 2^{-l}=1$。左侧的一半是公平抛币前 $2d+1$ 次中至少出现 $d+1$ 次正面的概率，按第 $d+1$ 次正面的位置分解即可。因 $2D-r\le30$，所以
$$ 2\sum_{D\le15}\operatorname{Tr} Z_D\le\sum_{j+k\le30}Y_{jk}.\tag{10}$$

取 $R_0=48$。固定 $z$，在 $|d|^2\le R_0$ 积分，充分大 $N$ 时该盘在环面上单射。记
$$ W_z=\int_{|d|^2\le R_0} n_{z+d}\,d\mu(d)
 =\sum_{j\ge0}w_j a_j^\dagger a_j,\quad
 w_j=\int_0^{R_0} e^{-x}x^j/j!\,dx.$$
$j\le30$ 时 $w_j=\Pr(\mathrm{Pois}(48)>j)\ge1-48/18^2>4/5$。在任一剩余粒子向量 $\phi$ 上，
$$
 (4/5)^2\sum_{j+k\le30}\|a_j a_k\phi\|^2
 \le\sum_{j,k} w_jw_k\|a_j a_k\phi\|^2\le\|W_z\phi\|^2.
$$
后一不等式来自正规排序，收缩项是正的单粒子算子平方的二次量子化。更具体地，先对有限和将 $W_z=d\Gamma(T)$ 对角化，则正规序部分是 $W_z^2-d\Gamma(T^2)$，再取极限。无需假定所有 $a_j$ 正交。

由向量值 Cauchy 不等式，
$$\|W_z\phi\|^2\le R_0\int_{|d|^2\le R_0}
 \langle\phi,(P_{z+d}+\kappa_{z+d}n_{z+d})\phi\rangle d\mu(d)
 \le R_0\left(\tfrac32\langle\phi,H\phi\rangle+(1+o(1))R_0\|\phi\|^2\right).$$
用到了 $n_w^2=P_w+\kappa_w n_w$ 与 (8)，此处 $H$ 也表示同一环面上剩余粒子的接触算子。取 $\phi=b_z^2\psi$ 对 $z$ 积分，结合 (10)，得到
$$\boxed{\sum_{D\le15}\operatorname{Tr} Z_D
 \le (1800+o(1))h+56.25 Q.}\tag{11}$$

## 7. 合并

由 (2)、(5)–(7)、$X_1=0$ 和 (1)，
$$
 \langle H^2\rangle\ge (1-0.54-o(1))h
 +(1-1.87/2-o(1))Q-\delta Y-\epsilon\sum_{D\le15}\operatorname{Tr} Z_D.
$$
代入 (9)、(11)，得到
$$
 \langle H^2\rangle\ge
 (1-0.54-0.06\cdot5-0.000012\cdot1800-o(1))h
 +(1-0.935-0.06\cdot0.625-0.000012\cdot56.25-o(1))Q
$$
$$=(0.1384-o(1))h+(0.026825-o(1))Q.$$
第二个系数最终为正。对任意正本征值代入本征向量即可。整个比较相对于能量 $h$ 和非负四体量 $Q$，没有与态范数成正比的加性误差。还原单位，并对有限多个小 $N$ 取最小正谱隙，得到命题。

### 7.1 一个显式的充分阈值

这里把上面的渐近估计量化，以便排除随粒子数放大的隐含常数。取 $N\ge100$，$\nu=10^{-6}$。对 $a\ge 1$，按最大范数为 $k$ 的格点有 $8k$ 个，
$$ \sum_{m\in\mathbb Z^2\setminus\{0\}} e^{-a|m|^2}\le 8e^{-a}/(1-e^{-a})^2. $$

* 在半径 1 的双圆盘上去局部规范和高斯后，非零格矢项的模至多 $e\exp(-(|\lambda|-2)^2/2)$。取系数时至多乘 $\sqrt{i!j!}\le720$。因 $P>25$，可用 $e^{-\pi N|m|^2/2}$ 上界内部高斯，其中 $\lambda=Pm$。故 $i,j\le6$ 的交换子误差至多 $e^{-N}$，包括 $|\kappa_z-1|$。第 3 节双收缩误差同样至多 $e^{-N}h$。
* 证书同时检查 $\sum_t\operatorname{Tr} A^t<7$。由正定性和矩阵阶数，$\sum_{t,x,y}|A^t_{xy}|\le25\cdot7$。由 $[a_j B_p,a_j B_p]_\psi\le 2Nh$ 及 Cauchy 不等式，(5) 的总误差不超过 $350Ne^{-N}h<\nu h$。
* 对 (2) 的积分尾用 $1_{x\ge P^2/9}\le e^{(x-P^2/9)/2}$，尾至多 $2^{16}e^{-\pi N/9}<\nu$。又 $\sqrt{48}<P/2$，故 (11) 中圆盘可用。
* 对 (9) 取最近格点基本域 $[-P/2,P/2]^2$，其中 $|d+Pm|\ge P|m|/2$ 对 $m\ne0$ 成立。以 $a=\pi N/8$ 用上面的格点和，周期化高斯至多 $1+\nu$。由 (8) 直接得到 $Y\le 5.001h+0.626Q$，而 (11) 中 $h$ 的系数至多 $1800(1+\nu)^2<1801$。

故 $h,Q$ 的系数分别至少为
$$1-2\nu-0.54-0.06\cdot5.001-0.000012\cdot1801>0.138,$$
$$1-1.87/[2(1-\nu)]-0.06\cdot0.626-0.000012\cdot56.25>0.026.$$
尤其 $H^2\ge0.1H$。对所有 $N\ge2$ 可取
$$c=\min\left\{\frac1{40\pi},\min_{2\le n<100}\frac{\ell_B^2\Delta_n}{g}\right\}>0.$$

## 附录 A. 不用谱隙去掉密度分子估计的对数损失

本节使用交接报告的密度记号，动量以 $\ell_B^{-1}$ 为单位，$M=2N$，$p_m=\sqrt{2\pi/M}\,m$，$m\in\mathbb Z^2$。令 $t_m$ 为导引中心 Weyl 算子，$s_m=N^{-1}\omega(\rho_{-m}\rho_m)$，$c_m=s_m-1$，$\omega$ 为基态等权混合。$c_m$ 在模 $M$ 意义下周期，因为 $t_{m+Mn}$ 与 $t_m$ 只差标量相位。

对两个粒子记 $U_m=t_{-m}\otimes t_m$。单粒子 Weyl 矩阵除单位元外迹均为零，由与两个生成元的共轭关系即得，因此构成正交矩阵基。交换算子等于 $M^{-1}\sum_{n\bmod M}U_n$，可在矩阵单位基验证后作酉换基。因玻色对称性，$c_m=(N-1)\omega(U_m)$ 中可在 $U_m$ 右边乘交换算子。两份 Weyl 相位相乘，给出
$$c_m=M^{-1}\sum_{n\bmod M}e^{\pm 2\pi i m\times n/M} c_n.$$
乘 $e^{-a|p_m|^2}$ 并作二维 Poisson 求和，旋转正方格后得到
$$\sum_m e^{-a|p_m|^2}c_m=\frac1{2a}\sum_m e^{-|p_m|^2/(4a)}c_m.\tag{12}$$
取 $a=1/4$，用 $s_m\ge0$ 和零接触能恒等式 $\sum_m e^{-|p_m|^2/2}s_m=\sum_m e^{-|p_m|^2/2}=O(N)$ 即得
$$\sum_m e^{-|p_m|^2/4}s_m=O(N).$$
此推导对任意玻色零模都成立。对 $k=(\sqrt{\pi/N},0)$，令 $v_p=e^{-|p|^2/2}$。由二阶中值估计与 $|\sin x|\le |x|$，
$$\sin^2(p\times k/2)|v_{p+k}+v_{p-k}-2v_p|
 \le C |k|^4 e^{-|p|^2/4}.$$
投影接触作用的 Fourier 系数为 $gv_p/(2A_N)$，其中 $A_N=4\pi N\ell_B^2$。用 $[\rho_p,\rho_k]=\pm 2i\sin(p\times k/2)\rho_{p+k}$ 两次，移求和指标，得到
$$ f_N(k)=\frac{1}{2N}\omega([\rho_{-k},[H_N,\rho_k]])
 =\frac g{A_N}\sum_p s_p\sin^2(p\times k/2)(v_{p+k}+v_{p-k}-2v_p)
 \le C\frac g{\ell_B^2}N^{-2}.$$
这里最后一步独立于第 1–7 节。

现在使用第 7 节的谱隙结论。两共同基本磁平移在二维基态空间反对易，故不可约，其平方均为标量。沿相应方向的一次平移使最低密度模式获得 $e^{\pm i\pi/N}$，平方相位非一，故基态间矩阵元为零。于是 $\Delta_N s_N(k)\le f_N(k)$，从而 $s_N(k)=O(N^{-2})$。位置密度平方的对角项保持不变，非对角项有两份单粒子形状因子，故
$$ V_N=N(1-e^{-\pi/(2N)})+Ne^{-\pi/(2N)}s_N(k)
 =\frac\pi2+O(N^{-1}). $$
没有从中推出 $V_N-\pi/2=o(N^{-1})$。

## 附录 B. 对交接报告第 17 节的复核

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
