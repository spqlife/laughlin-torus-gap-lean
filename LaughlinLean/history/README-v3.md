# 正方环面玻色 Laughlin 接触模型的 Lean 4 形式化

**结论仍有条件。** 原题要求从环面最低朗道能级的物理算子出发证明与粒子数无关的正谱隙。本工程证明一组代数、矩阵、径向积分与比较定理。尚未在 Lean 中构造该物理模型并验证全部输入。原候选证明保留在 paper/，本轮更新以 Lean 定理签名为准。

## 复跑

固定 Lean 4.19.0，mathlib v4.19.0。解压后进入含 lean-toolchain 的目录，使用 Bash、elan 和 Git。

```bash
sha256sum -c SHA256SUMS
lake update
lake exe cache get
lake env bash check.sh
```

默认逐模块编译。内存充足时可用 `GAP_JOBS=2 lake env bash check.sh` 并行跑较小的块。大块保持串行。建议优先使用脚本，直接全并行构建可能超出内存。用 `GAP_BUILD="$PWD/fresh" lake env bash check.sh` 可指定新的对象目录。旧的额外测试需另传 `--extras`，主入口不导入它们。

本轮使用 Lean 4.19.0 官方二进制、同版 mathlib 源码、清单固定的依赖及其缓存，以显式 LEAN_PATH 编译。干净对象目录先重编到 Normalization，再在同一目录编译 Moment、Disk、Refined 和最终入口。两段记录分别为 logs/kernel-run.log、logs/final-run.log。第一段运行时脚本被更新，其旧进程在完成 Lean 入口后读到了错位的 shell 命令，因此日志末尾留有报错。定稿后对 check.sh 做了 Bash 语法检查，复用该次重建的 16 个块，在相同对象目录重新执行脚本的第 1–12 和 26–34 行，覆盖 Kernel 至 Refined 和最终入口。复验见 logs/tail-run.log。MainCheck.log 是最终入口的公理输出。未在空白机器上重测 Lake 的依赖下载。交接包不含编译对象及第三方依赖。

## 证明路径

| 模块 | 可直接使用的结论 |
|---|---|
| Schur、Aux0–3、Four | 旧的整数 Schur 证书证明上三角表定义的实二次型非负 |
| Quick、QuickSound、Blocks、Kernel | 以按需取值替换数组归约，证明查表等价，再逐块用内核归约证明原始 checkAssembly。kernel_entries 覆盖两个方向 |
| Expansion、Normalization | 对任意交换环证明三体 poly、二项式 bin、生成元 gen 与四体 phi 的齐次展开。核对索引、因子 2 和阶乘清分母 |
| Gram | 证明表的递归 form 等于双重求和。对任意复半正定矩阵用共轭转置分解构造实部和虚部的正线性泛函 |
| Bridge、Certified | 用已重算的表证明四体拉回的恒等式和上界。gram_comparison 不再需要抽象的 four_id，也不需单独假设 Z 的符号、有限系数和交换项的可和性 |
| Sharp | 收紧三体代价，有限通道和无限尾均在 Lean 中证明 |
| Moment、Disk、Refined | 证明每个通道非负、对角和分解、抛币覆盖、径向积分与加权比较。refined_comparison 使用新的局部矩输入 |

### 1. 四体匹配和第 7.1 节

`Gap.kernelAssembly` 证明 `Gap.checkAssembly = true`。四体查表的所有指标，包括空块和奇数次数，均由原始定义重算。此定理只依赖 propext、Quot.sound。每个具体块仅依赖 propext。旧 Optional/Fast.lean 仍包含此前的编译器辅助对照，不进入主证明。

若第 i 个生成元的指数为 (a,b,c)，令

$$B(h,v)=(-2h^2-v^2)^a(-2hv^2)^b(h^4-h^2v^2)^c.$$

对任意合法 i 和 T≥D，`phi_expansion` 给出

$$B(2u-y-z,2(y-z))(2u+y+z)^{T-D}
=\sum_{p+j+k=T}\mathrm{phi}(D,i,p,j,k)u^py^jz^k.$$

这里没有依赖随机取值插值。证明用二项式定理、有限和换序和截断范围的精确重排。若 x=(p,j,i)、y=(q,l,k)，T=t+i+k，C=T−D≥0，则 `contract_spec` 证明

$$\mathrm{contract}\, 2^t t!4^C C!
=2\,\mathrm{divisor}(D)\,\mathrm{raw}_{xy}^t\,p!j!q!l!i!k!
\,\mathrm{phi}(D,a,p,j,k)\,\mathrm{phi}(D,b,q,l,i).$$

此式中的 a,b 是生成元编号。T<D 时原定义直接返回零。这里证的是整数提取公式，与连续场旋转基之间的关系尚需证明。

### 2. Gram 输入的含义

辅助矩阵 A t 应为吸收了两侧平方根权重的复 Gram 矩阵，auxValue 再除以 10¹⁴。四体 G D 索引生成元，预期为生成元展开系数的 Gram 矩阵，含文稿 Z 的 1/2。物理相对指标是 2r。channel、zeroPart 和 tracePart 通过 fixedWeight 拉回，fourValue 独立使用原始表的 contract 求和。即使生成元线性相关仍可计算。

`four_identity` 在这些坐标下证明

$$\sum_{D<16}\frac{\langle\mathrm{fourTab}_D,\Re G_D\rangle}
{10^{14}\mathrm{extra}(D)}
=1.87\,zZero+11\cdot10^{-6}\,zTrace-fourValue.$$

`four_bound` 对任意相应半正定 G 成立。没有证明物理态总能给出满足所有等式的 A 和 G。

### 3. 两组新常数

同一组整数证书中，三体不等式的最小可行代价系数由 m=3 限制。精确比值见 logs/digits.txt。取 0.053606，另计交换子误差 0.00001。沿用 Z≤1801h+225Q 时，`gram_comparison` 给出

$$0.1795h+0.00646Q\le h_2.$$

进一步沿第 6.2 节取半径平方 36。用微积分基本定理证明

$$w_j=\int_0^{36} e^{-x}\frac{x^j}{j!}\,dx
=1-e^{-36}\sum_{i=0}^{j}\frac{36^i}{i!}.$$

由指数级数下界得 w₁₅≥0.999、w₃₀≥0.815。若 j+k≤30，至少一者不超过 15，故 wⱼwₖ≥0.81。记 Yⱼₖ 为第 6.2 节的非负模式量，与三体代价 Y 区分。需要验证 modes 以及新的局部矩估计

$$\sum_{j+k\le30}w_jw_kY_{jk}
\le 36\left(6Q+(1+10^{-9})^2\,36h\right).$$

由抛币恒等式与权重界，左端至少为 1.62 zTrace。由此 Lean 得到 zTrace≤801h+134Q，进而

$$\boxed{0.1905h+0.00746Q\le h_2}.$$

这需要 D≤30 的半正定 Gram 数据及新半径下的矩估计。不能从原 Z 的上界单独得到。若本征态代入成立，refined_eigenvalue 给出无量纲 λ≥381/2000。原题的物理单位还要乘 g/(4πℓ_B²)。

## 独立核验和剩余问题

```bash
python -I -S verification/verify_gap.py
python -I -S verification/torus_audit.py
python -I -S verification/digits.py
python -I -S verification/negative.py
```

前两份复现旧记录。第三份只读 search/data 和 Lean 表，使用平衡进制代入，取 z=1、y=2⁹⁶、u=y¹⁶，借齐次性恢复每个系数。它直接形成四个中心化坐标的初等对称式，核对所有 274 个有序元素、秩和两个常数组合。D=12、14、15 的生成元数各比秩多 1。第四份脚本在临时副本中分别将原始表和第 12 块中的一个数加一，均被独立核验拒绝。程序只用于找错。入口无需 Python。旧日志 numeric.txt 是上次浮点记录。

主要缺口见 START_HERE.md。特别需要证明实际的 aux_id、single、disk、err_le、Yle、modes、moment 和加权可和性。当前没有从 LLL 的定义导出这些命题，也没有形式化小系统拼接。未发现有限证书的反例不排除连续推导有误。
