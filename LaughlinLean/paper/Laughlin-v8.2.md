# 方形环面 Laughlin 模型 v8.2

## 结论与阅读顺序

在 v8.1 的轴向乘子为 1 的方形环面模型中，令 $N\ge16$，$M=2N$。v8.2 证明
$$
\dim_{\mathbb C}\ker H_{\rm Lean}=2,\qquad
\operatorname{Spec}(H_{\rm Lean})\subset\{0\}\cup[381/2000,\infty).
$$
零能与正能都存在。见 `Proof82/Quotients.lean` 的 `half_exact_ground_gap`。原有的正谱排除来自 v7，零能下界与正谱非空来自 v8。新增的核维数上界已经对实际算子消除了 v8.1 的 `HasRegularQuotients` 前提。证明使用 v8.1 的质心空间维数定理。

对以一阶磁方程定义的最低朗道能级和以对角限制定义的接触型，`Proof82/MagneticGap.lean` 的 `magnetic_ground_gap` 给出
$$
0\in\Sigma,\qquad \Sigma\cap(0,\infty)\ne\varnothing,\qquad
\Sigma\subset\{0\}\cup\left[\frac{381}{8000\pi}\frac{g}{\ell_B^2},\infty\right).
$$
这里 $g,\ell_B>0$。可从 `logs/v82-inspect.log` 阅读 Lean 展开的定义、参数和定理签名。符号 $n=N-2$ 用于把参与接触的两个坐标单独列出。

## 1　从双零到有限维插值

去掉 v8 的单粒子非全纯权重，记一个核向量的对称全纯振幅为 $F$。在单位周期坐标中，$V$ 是 $M$ 条去权重轨道的线性包，故 $\dim V\le 2N$。这里只用上界。任取其余坐标，每个单变量切片属于 $V$。

固定 $N-2$ 个坐标，把剩下的两变量写为 $F(z,w)=\sum_i f_i(z)g_i(w)$，这是有限和。零能条件给出 $F(t,t)=0$。对角线方向求导得 $\partial_1 F+\partial_2 F=0$，交换对称使两项相等，所以一阶偏导数也消失。Lean 的 `diagonal` 直接对有限和使用一变量乘积求导法则。无须先在多复变量解析函数环内做除法。

沿用 v8 符号
$$
c=(1+i)/2,\quad T(z)=\vartheta(z\mid i),\quad R(z)=T(c+z)T(c-z),\quad
J(l)=\prod_{i<j}R(l_i-l_j).
$$
对列表 $l$ 定义
$$
r_l(t)=\prod_{a\in l}R(t-a),\qquad
V_l=\{f\in V:f(a)=f'(a)=0\quad(a\in l)\}.
$$
令 $\mathcal C$ 是 v8.1 中的二阶质心空间，维数为二，以 $C,R$ 为基。其中 $C(z)=\vartheta(2z\mid 2i)$。两者都是偶函数。当 $|l|=N-1$ 时，
$$
D\longmapsto D(t+\textstyle\sum l)r_l(t)
$$
将 $\mathcal C$ 单射到 $V_l$。其像落入 $V$ 由 v8 的磁提升与单粒子完备性推出。$R(0)=R'(0)=0$ 保证双零。$r_l$ 非恒零，故单射性来自一变量恒等定理。这里允许 $l$ 内有重复坐标。

若 $|l|<N-1$，把它补到 $N-1$ 项即可知 $V_l$ 至少含两个独立整函数 $f,g$。它们的 Wronskian $f'g-fg'$ 非恒零，否则 $f/g$ 在一个 $g\ne0$ 的开圆盘上是常数，恒等定理将给出全局线性相关。因而对一般位置的 $b$，映射 $f\mapsto(f(b),f'(b))$ 在 $V_l$ 上满射到 $\mathbb C^2$。秩与零度公式给出
$$
\dim V_{b::l}+2\le\dim V_l.
$$
本文的“一般位置”有严格的局部含义。对任意基点，可取某个去心邻域，使其上所有点均满足所需性质。有限次交和沿非退化复仿射函数拉回都保持这一性质。见 `Analytic.lean` 与 `Jets.lean`。

## 2　核心两变量步骤

固定长度 $N-2$ 的列表 $l$，记 $s=\sum l$。假设 $\dim V_l\le4$。一般位置的 $b$ 给出 $\dim V_{b::l}\le2$，所以上述质心试探函数已张成整个切片空间。写
$$
F(t,b,l)=D_b(t+b+s)\,R(t-b)r_l(t),\qquad D_b\in\mathcal C.
$$
若 $F(t,a,l)\equiv0$ 且 $r_l(a)\ne0$，要推出整个两变量函数恒零。对一般位置的 $b$，先有 $D_b(a+b+s)=0$。取
$$
w=-a-2b-2s.
$$
由于 $w+b+s=-(a+b+s)$，偶性给出 $F(w,b,l)=0$。交换后对 $w$ 的切片有两个零点
$$
D_w(u)=D_w(v)=0,\qquad u=a+w+s,\quad v=b+w+s.
$$
为什么这两次求值独立？取 $P_u(t)=T(c+u+t)T(c+u-t)$。其水平和竖直平移律保证 $P_u\in\mathcal C$，并且 $P_u(u)=0$。在 $u,v$ 两点上用 $C,P_u$ 检验，行列式为
$$
C(u) T(c+u+v) T(c+u-v).
$$
三个自变量对 $b$ 的斜率分别是 $-2,-3,-1$，所以一般位置上乘积非零。消去 $R(a-b),R(a-w),R(b-w),r_l(b)$ 时也仅排除各自的离散零点。于是 $D_w=0$。再用一次解析延拓即得 $F(x,y,l)=0$ 对所有 $x,y$ 成立。完整证明见 `Pair.lean` 的 `pair_rigid`。证明从未要求 $D_b$ 随 $b$ 解析变化。

## 3　逐个释放固定坐标

若 $|l|=N-2-k$ 且 $\dim V_l\le2(k+2)$，在 $r_l(a)\ne0$ 时，凡含固定列表 $a::l$ 的构型都为零，就能推出凡含 $l$ 的构型都为零。对 $k$ 归纳。底层为第 2 节。归纳步额外固定一般位置的 $b$，使维数上界降二且 $r_{b::l}(a)\ne0$。由归纳假设释放 $a$，最后对 $b$ 用恒等定理。见 `unfreeze`。

从空列表逐次选取一般位置的坐标，使每次维数上界降二并保持 $J(l)\ne0$。由上段释放性质，最终存在长度 $N-1$ 的固定列表 $l$，使得整个振幅由这一个切片唯一决定。该切片可写作 $B(t+\sum l)r_l(t)$。取 $D=B/J(l)$，此处只除以一个已证非零的常数。应用唯一性于
$$
F(k)-D(\textstyle\sum k)J(k)
$$
就得到所有长度 $N$ 的构型上的分解，包括多重碰撞点。见 `Descent.lean` 的 `factor`。由此构造 $G(k)=D(\sum k)$，直接验证 `QuotientLaw`，再调用 v8.1 的核维数桥梁。

## 4　物理归一化与一阶磁方程

令 $b=\ell_B$，$z=(X+iY)/(\sqrt2 b)$。对实可微复函数定义 $2\partial_{\bar z}s=Ds(1)+iDs(i)$。`Ladder.lean` 用实 Fréchet 导数证明
$$
2\partial_{\bar z}s+zs=0\quad\Longleftrightarrow\quad
e^{|z|^2/2}s(z)\text{ 全纯}.
$$
自动因子按给定磁边界保留。该等价逐个粒子应用到对称波函数的切片。

`Area.lean` 从物理平面限制在一个正方形上的 Lebesgue 测度出发，经缩放与折回，得到 $d\mu=2\pi b^2d\rho$。物理边长平方为 $4\pi Nb^2$。记 $A=2\pi b^2$。在同一未归一化函数上，范数平方乘 $A^N$，对角限制接触型乘 $gA^{N-1}$。每对粒子的周期 δ 按重复坐标只积分一次来定义，对称性下无序对数为 $N(N-1)/2$。

对任意磁测试波函数极化两个实二次型得到弱本征值方程。由 v8 的酉对应和接触矩阵等式，`physical_spectrum_iff` 和 `magnetic_spectrum_iff` 证明
$$
e\in\Sigma\iff (4\pi b^2/g)e\in\operatorname{Spec}(H_{\rm Lean}).
$$
这给出了双向谱对应，且没有要求预先给出本征函数的归一化常数。

## 5　边界和复验

- 已形式化的一阶方程对应对称规范下的最低朗道条件。若从二阶磁拉普拉斯的自伴实现出发，证明本征截面光滑、分部积分无边界项和动能平方分解仍使用 v8 文稿的解析论证。此次没有把椭圆正则性或自伴实现写入 Lean。
- 固定使用 v8 的方形环面、正磁场方向和轴向乘子。一般边界扭角与反向电荷的酉或反酉对应未在本版检查。
- `finite_prefix_gap` 对 $2\le N<16$ 接受有限的正无量纲能量集合，证明取有限并再加入 $381/(8000\pi)$ 的最小值即可统一所有规模。它没有构造这 14 个小系统。对原题，纸笔上可使用有限维性、给定的二维核，以及对称空间维数 $\binom{3N-1}{N}>2$。缩放消去 $g/b^2$ 后各集合固定。没有断言小系统也满足同一个显式常数。
- v8.2 使用了另一条证明核上界的路径。旧文稿关于 theta 全部零点及多复变量整除的各独立断言没有逐句移植，也没有作为假设引入。
- 旧主图的 34 个对象沿用同一环境内此前编译的 v7 对象，已逐文件确认两个版本的 Gap 源码相同。其余主图模块、15 个 Extension 模块和新版模块在本轮编译。Gap、V8、V81、V81Bridge 四个入口的 226、35、10、4 条公理报告分别与原包一致。新入口另列 25 条公理报告。未重新运行旧版数值压力测试。复验命令见项目根目录 START_HERE.md。
