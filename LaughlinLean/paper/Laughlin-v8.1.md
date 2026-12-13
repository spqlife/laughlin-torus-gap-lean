# Laughlin 8.1　质心空间恰好二维

**结论已由 Lean 4.19.0 验证。** 沿用 v8 的 `Gap.Laughlin.LevelTwo`。设 $D$ 是整个复平面上的全纯函数，满足

$$
D(z+1)=D(z),\qquad D(z+i)=e^{2\pi-4\pi i z}D(z).
$$

所有这样的 $D$ 构成复向量空间 $V$。本版证明 $\dim_{\mathbb C}V=2$。v8 已构造的 $C,R$ 因此构成一组基。源码入口为 `Extension/Center.lean`。

```lean
theorem Gap.Laughlin.center_finrank :
    Module.finrank ℂ Gap.Laughlin.centerSpace = 2
```

## 为什么两个系数足够

令 $d_k=\int_0^1 e^{-2\pi ikx}D(x)\,dx$，其中 $k$ 遍历所有整数。

1. **平移积分路径。** 对整函数 $e^{-2\pi ikz}D(z)$ 应用矩形边界积分定理。左右两边因周期性抵消，水平积分可移到任意高度。取高度 1，得到 $d_k=e^{2\pi(k+1)}d_{k+2}$，即
   $$d_{k+2}=e^{-2\pi(k+1)}d_k.$$
2. **双向递推。** 指数因子恒不为零。如果 $d_0=d_1=0$，沿奇、偶两条序列向正负两端递推，所有系数都为零。
3. **从系数回到函数。** 再用第一步，任意高度 $t$ 的连续周期函数 $x\mapsto D(x+it)$ 的 Fourier 系数也全部为零。零序列绝对可和，故可用连续函数的 Fourier 重构定理逐点推出 $D=0$。这里无需预设一般整函数的 Fourier 级数收敛。
4. **维数。** 复线性映射 $D\mapsto(d_0,d_1)$ 为单射，故维数至多为二。取 $c=(1+i)/2$，v8 给出 $R(0)=0$、$C(0)\ne0$、$R(c)\ne0$，从而 $C,R$ 线性无关。

## 核验与边界

从空的项目对象目录只复编 Factors、Center 和 V81，使用现有 mathlib 缓存。五项公理报告只涉及 Lean 标准公理。把递推因子的指数反号后，原证明无法通过。复验命令为 `lake env python -I -S verification/center_check.py`，需要先准备好 mathlib v4.19.0 依赖。完整报告在 logs/v81-axioms.log 和 logs/v81-check.log。

**本版完成 v8 证明稿第 5 页第 4 步。** 要形式化整个零能空间的二维结论，仍需证明任意零态去除规范因子后都能整除相对乘积 $J$，并且商只依赖坐标总和且满足上述平移律。现阶段 Lean 对完整核的无条件结论仍是维数至少为二。谱隙下界 381/2000 不变。
