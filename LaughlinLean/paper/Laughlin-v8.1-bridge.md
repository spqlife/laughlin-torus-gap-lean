# Laughlin 8.1　第三项 · 接回原哈密顿量

**Lean 条件定理。** 在 v8 的方形环面半填充模型中，对每个 $N\ge16$，
$$
\mathrm{HasRegularQuotients}\quad\Longrightarrow\quad
\dim_{\mathbb C}\ker H_N=2.
$$

定理名为 `Gap.Torus.Period.Theta.half_kernel_eq_two_of_quotients`。目标算子直接使用 v8 的 `halfFilling`。附带的 $N=16$ 调用保留了商存在的前提。

## 唯一待接入的假设

对每个核向量 $x$，存在函数 $G_x$ 满足第二项的 `QuotientLaw`，并对任意长度为 $N$ 的构型 $w$ 满足
$$
\mathrm{amp}_x(w)=\mathrm{weight}(w)\ G_x(w)\ J(w).
$$

这里使用 v8 以单位周期坐标表示的未归一化振幅。等式包括多重碰撞点。假设中没有要求选择 $G_x$ 的操作线性，也没有预设核维数。它实际包含存在性、全纯延拓、置换对称和磁平移律，仍需从零能条件推出。

## 为什么不必证明取商线性

1. 第一项已经证明质心空间 $V$ 恰好二维。把 $D\in V$ 映为 $\mathrm{weight}(w)D(\sum w_a)J(w)$，在错误粒子数上置零，得到线性映射 $T$。其像维数至多为二。
2. 第二项给出每个合格的 $G_x$ 都等于某个 $D_x(\sum w_a)$。因此核向量的振幅都落入 $T$ 的像中。
3. v8 的振幅映射本身线性且单射。把它的陪域限制到 $\operatorname{im}T$，得到 $\dim\ker H_N\le2$。结合 v8 无条件证明的两个独立零态，即得条件结论。

## 核验与下一处缺口

新增四项公理报告见 logs/v81-bridge.log。定义展开及边界值调用见 logs/v81-inspect.log。先前两项独立复编通过，递推指数反号和把总和错写成差均被检出。

**无条件结论仍是完整核维数至少为二。** 下一步可单独验证任意核振幅在一对粒子的相对坐标上至少二阶消零，再处理所有格点上的因子和多重碰撞交点。此前已证明的统一谱隙下界不依赖这些步骤。
