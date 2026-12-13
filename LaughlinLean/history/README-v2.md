# 环面玻色 Laughlin 谱隙的 Lean 4 部分形式化

**状态**　这里有一个经过 Lean 核验的条件性比较定理和有限证书。尚未从环面 Hamiltonian 的定义出发形式化证明统一谱隙。配套的数学候选证明保存在 `paper/`，其中“原稿”“独立程序”等称呼指此前的数学稿与 Python 核验。

## 从哪里读

先看 `Gap/Comparison.lean` 的 `Gap.comparison`。它的输入是实数、非负序列和对二次型的正线性泛函，结论为

$$0.145h+0.002Q\le h_2.$$

物理解释应为 $h=\langle H\rangle$、$h_2=\langle H^2\rangle$，$H$ 以 $g/(4\pi\ell_B^2)$ 为单位。Lean 还没有构造这个解释。若代入归一化正能本征态，最后一步 `Gap.eigenvalue_bound` 给出 $\lambda\ge29/200$。

## 复跑

工程固定 Lean 4.19.0 和 mathlib v4.19.0。解压后在含有 `lean-toolchain` 的根目录执行下列命令，需要有 elan、Git、Bash 和下载依赖的网络条件。

```bash
lake update
lake exe cache get
lake env bash check.sh
```

如需同时重算四体整数表和一个较慢的内核样本，把最后一行换成

```bash
lake env bash check.sh --extras
```

主模块也可以用 `lake build Gap` 构建。打包前在本地以匹配的 Lean 与 mathlib 依赖路径直接调用 Lean 逐模块编译，核验了主入口和两个额外文件。没有在空白机器上重新下载整套 Lake 依赖。记录见 `MainCheck.log` 和 `ExtraCheck.log`。工程不含已编译对象、Lean 工具链或 mathlib 源码。

## 信任边界

| 部分 | 本次完成的检查 |
|---|---|
| `Schur.lean` | 用实数上的配平方证明无分数消元步骤的可靠性。行和表长度在每个步骤匹配。 |
| `Aux0.lean` 至 `Aux3.lean` | 23、25、25、23 阶原始整数矩阵在任意实向量上的二次型非负。这里证明的是所需的半正定性。 |
| `Four.lean` | 16 组清分母后的四体比较表半正定，包括零空间和线性相关的生成元。该结论针对文件中明确给出的表。 |
| `Coeff.lean`、`Three.lean` | 由四张原始表重算 $e_0,\ldots,e_9$、$\eta$、迹界和整除检查。证明 $m\ne1$ 时所有通道的不等式及在可和假设下的无穷求和版本。 |
| `Coins.lean` | 对所有自然数 $d$ 证明 $\sum_{j=0}^d\binom{d+j}{d}2^{-(d+j)}=1$。 |
| `Comparison.lean`、`Closure.lean` | 在明确列出的表示和估计下推出最终系数、正本征值下界。另有占据数与低阶权重引理。 |
| `Assemble.lean` | 定义四体整数重算公式、比较布尔值和提取逐项相等的引理。 |
| `Optional/Fast.lean` | 用 `native_decide` 检查 16 个块的所有元素与原始表重算结果匹配，包含转置方向。这个额外结论依赖 `Lean.ofReduceBool`。 |
| `Optional/Sample.lean` | 对 $D=0$ 的完整重算匹配另用 `decide +kernel`，运行明显更慢。 |

主入口 `Gap.lean` 不导入 `Optional/`。其列出的定理依赖只涉及 `propext`、`Classical.choice`、`Quot.sound` 或其中子集。所有 Lean 源码均未使用占位证明、手写公理或关闭证明检查的选项。四体表的非负性与四体表来自何处是两个独立命题。完整重算的编译器辅助结论不在主入口的依赖图里。

## 具体的数学接口

表按上三角存储。首行为 $(a,u)$，后续子表为 $M$。证明器检查整数等式 $aM=uu^\top+dN$ 及 $a,d>0$。于是

$$a\,q(x_0,x)=(a x_0+u^\top x)^2+d\,q_N(x).$$

递归至空表或精确消去零行，即得实二次型非负。外部 Python 仅提供整数见证。生成器计算错了会导致 Lean 校验失败，或使表与重算公式不一致。

四体块采用复核稿第 7.1 节的初等对称多项式生成元。检查的是误差系数 $11/10^6$ 的版本。每个块已乘正整数 $10^{14}\operatorname{extra}(D)$，而 `rebuilt` 采用 $10^{14}\operatorname{divisor}(D)$。额外检查以交叉乘法比对。与正文旋转系数公式的代数等价还需另作形式化证明。三体系数同样从第 7.1 节的整数展开入手。

`Gap.comparison` 用 `aux_id` 和 `four_id` 两个等式要求相应实数能写成这些表的正线性泛函之和。它们编码了表示问题，不会由数值正性自动产生。实际实现时可以在有限维扇区上先对 Gram 矩阵因式分解，再把实部和虚部所给的有限个向量代入二次型。这可避免要求对定义域中所有函数作积分。

## 剩余工作

1. 定义磁通 $M$ 的环面 LLL、扭角、玻色对称幂、求值场与物理接触作用。目标定理必须量化这些对象。
2. 证明再生核周期化、收缩展开、质心积分规则、对称化覆盖、级数可和性。把这些结果接到 `single`、`aux_id` 和 `four_id`，而非把它们另行公理化。
3. 从单模式占据、盘内二阶矩和高斯尾证明 `disk`、`err_le`、`Yle`、`Zle` 的数值界。当前 Lean 的系数合并以这些界为假设。
4. 让全部四体匹配通过内核复算。推荐按总次数和指标对缓存并证明中间值，再把匹配定理与表示等式直接连接。
5. 用真实本征向量实例化比较定理，再处理小磁通。附录的静态结构因子也尚未形式化。

## 重建外部见证

不需要 Python 即可检查 Lean 文件。若要复现生成过程，在工程根目录用 Python 3.9+ 运行 `python tools/generate.py`。它会重写五个生成文件。原始整数表在 `tools/audit.py` 末尾。该脚本也可独立运行，使用有理数和特征多项式作交叉复核。
