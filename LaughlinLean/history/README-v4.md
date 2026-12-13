# Laughlin 环面接触模型 · Lean 4 第四版

**状态：已有条件性固定粒子数谱隙定理，完整环面命题仍未解决。** 最新入口为 `Gap.Fock.fixed_gap`。该定理接收一个满足局部解析条件的轨道系统和一个非零正能本征向量，并要求为这个向量提供通道数据。它证明无量纲本征值至少为 381/2000。工程尚未证明任意目标环面都能提供这些输入。

## 复跑

使用 Lean 4.19.0、mathlib v4.19.0、Bash、Git 和 elan。从含 lean-toolchain 的工程目录运行

```bash
sha256sum -c SHA256SUMS
lake update
lake exe cache get
lake env bash check.sh
```

脚本默认串行，较大块内存开销明显。可在内存允许时用 `GAP_JOBS=2 lake env bash check.sh` 并行运行前十二个块。指定 `GAP_BUILD="$PWD/fresh"` 可更换编译对象目录。主入口不导入 Optional。旧版的可选编译器辅助比对仅用作历史对照。

本次实际用 Lean 4.19.0 官方发行版、固定版本 mathlib 及其依赖缓存，通过显式 LEAN_PATH 在新对象目录分两段检查。先重编上一版 40 个模块，再编译 13 个新模块和最终 Gap.lean。两段记录在 logs/v4-base.log、logs/v4-new.log。最终入口的 74 项公理输出见 MainCheck.log，只有 propext、Classical.choice、Quot.sound 或其子集。未另行测试从零下载 Lake 依赖。包中不含工具链、缓存及编译对象。

## 从具体算子到条件性下界

| 模块 | 本轮新增的内容 |
|---|---|
| Fock、Orbitals | 占据数组态、有限维复 Hilbert 空间、升降算子、任意复系数叠加与相邻扇区的交换关系 |
| Ordering、Occupation | 非正交模式的正规排序等式和正收缩项、任意有限三角截断与极限、单模式占据数界 |
| Polarization、Local | 从标量 Parseval 到向量强收敛、Bochner 积分平方估计、盘和高斯局部估计 |
| Mixture、Field | 二项式混合、三体代价的可和性、积分后的局部二阶矩界与比较 |
| Contact、Hamiltonian | 双湮灭、双产生、接触 Hamiltonian 及其能量和平方范数的精确展开 |
| Frame、Spectrum、Sector | 从连续轨道构造场数据、对称性与非负性、固定粒子数限制和条件性正本征值下界 |

### 粒子数与截断

对有限轨道指标集 β，以总占据数不超过 n 的自然数向量为标准正交基标号。湮灭从上限 n+1 映到 n，产生反向映射。系数分别来自 √(vᵢ+1) 和 √vᵢ。升降跨越相邻空间，避开了在单个有限维空间中要求 [a,a†]=I 的迹矛盾。

`Frame β n` 的初始空间上限为 n+5。两次湮灭后还需三个相邻的降粒子步骤来证明单模式界。最终子空间 `sector β (n+5) (k+2)` 只保留粒子数恰为 k+2 的向量。若目标为 N≥2，可取 k=N−2、n=N，包含从二粒子开始的所有情况。定理要求非零本征向量，不要求已归一化。若选择的粒子数超过截断上限，子空间为零，不能提供该向量。

### 正规排序与占据数

对有限个可能非正交的模式和实权重 wᵢ，令 aᵢ 的产生系数为 cᵢₗ，W=∑ᵢ wᵢ aᵢ†aᵢ。内积第一变量反线性。Lean 证明

$$
\|Wx\|^2=\sum_{i,j}w_iw_j\|a_i a_jx\|^2+
\sum_l\left\|\sum_i w_i c_{il}a_i x\right\|^2.
$$

有限等式允许负权。进入三角区域 j+k≤30 的估计时使用非负径向权重。向量强收敛由标量二次型的极化和有限实正交基证明。

对单模式 a，令 r=a†、κ=[a,a†]>0，并以 b、c 表示下一层和再下一层的湮灭，t=c†。在产生向量 x=r y 上，占据数不等式的余量精确为

$$
\|bax\|^2+2\kappa^2\|x\|^2-2\kappa\|ax\|^2
=\|tcby\|^2+2\kappa\|cby\|^2.
$$

由 ar 的单射性和有限维性，对任意 x 可取 y 使 ar y=a x，且 ‖r y‖≤‖x‖。由此得到文稿 (8) 对应的二次型估计，进一步推出

$$\|a^\dagger ax\|^2\le\tfrac32\|bax\|^2+\kappa^2\|x\|^2.$$

### 积分估计

上一版的半径平方 36、wⱼwₖ≥0.81 及三体余量系数 0.053606 均保留。对固定中心 z，在标量 Parseval 与盘测度覆盖条件下，用强极限、正规排序和积分平方估计证明

$$\mathrm{localMass}\le36\left(6Q+(1+10^{-9})^2\,36h\right).$$

高斯侧只用有限 Bessel 界。对每个 m，Lean 证明

$$\sum_{j\ge0}(4/5)^j\binom{j}{m}2^m3^{-j}
=\frac{15}{11}(8/11)^m.$$

先固定有限个 m，再对 j 取极限，避免先假设无穷级数收敛。由 three 等式和折回测度界得到可和性及 Y≤5.001h+0.635Q。

### 平方与谱

令 b_z=∑ᵢ uᵢ(z)aᵢ，K(z,w)=∑ᵢ uᵢ(z)·conj(uᵢ(w))。对于紧度量空间、有限 Borel 型测度和连续系数，直接定义

$$H=\int b_z^{\dagger 2}b_z^2\,d\rho(z).$$

`Fock.square_energy` 已经证明

$$
\begin{aligned}
\|Hx\|^2={}&\iint\|b_w^2 b_z^2 x\|^2\\
&+4\iint\Re\left(K(z,w)\langle b_w b_z^2x,b_z b_w^2x\rangle\right)\\
&+2\iint\Re\left(K(z,w)^2\langle b_z^2x,b_w^2x\rangle\right).
\end{aligned}
$$

此分解没有调用环面谱隙假设。对满足 Frame、Channels 的数据，`Frame.quadratic_bound` 推出

$$0.1905\,\Re\langle x,Hx\rangle+0.00746 Q\le\|Hx\|^2.$$

`Fock.preserves_number` 和 `Fock.fixed_gap` 把该结论限制到固定粒子数的实际本征方程。换回物理单位还需证明此 H 等于原投影接触作用乘 4πℓ_B²/g。

## 假设审计

- `Gap/Frame.lean` 的 Frame 要求基域轨道 u、位移轨道 v、局部系数 jet，盘和高斯测度质量及支配关系，密度上下界、接触能平移不变、标量 Parseval 和 Bessel 界。位移变量与中心变量使用同一个紧基本域，盘和高斯都需先折回。
- `Gap/Spectrum.lean` 的 Channels 仍要求三、四体通道分解，半正定数据与 X₁=0，单收缩的质心积分求值，双收缩与 h 的比较，接触盘截断、辅助平方表示和误差界。特别是 square_energy 证明了精确分解，尚未对环面核计算分解中的积分。
- 还需从真实 LLL 构造这些数据，证明与原物理模型等价，并处理小磁通。故不能宣称已解决原题。原候选稿在 paper/，旧工程的代数证书说明在 history/README-v3.md。

## 独立核验

```bash
python -I -S verification/fock_exact.py
python -I -S verification/verify_gap.py
python -I -S verification/torus_audit.py
python -I -S verification/digits.py
python -I -S verification/negative.py
```

新程序在三轨道全纯单项式基上，以微分和乘法实现湮灭与产生，用阶乘内积和高斯整数避开浮点。28 个测试态覆盖 0 至 6 粒子，252 组有序模式对核对完整复数恒等式。负对照包括共轭方向和收缩系数。记录在 logs/v4-fock.txt。此计算只用于找错，Lean 主定理不依赖它。
