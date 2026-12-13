# Laughlin 8.1　零能空间上界的三项进展

1. [质心空间二维](paper/Laughlin-v8.1.md) · [Center.lean](Extension/Center.lean)
2. [固定总和的降维证明](paper/Laughlin-v8.1-relative.md) · [RelativeCenter.lean](Extension/RelativeCenter.lean)
3. [原哈密顿量的条件定理](paper/Laughlin-v8.1-bridge.md) · [KernelBridge.lean](Extension/KernelBridge.lean)

**当前边界**　质心空间恰好二维已无条件形式化。完整核的上界仍需 HasRegularQuotients。请先看 [Lean 展开的完整假设](logs/v81-inspect.log)。本版依次完成上述三项，首份短报告中的“仍需”反映该项完成时的状态。

原有 156 份 Lean 文件逐字节保留，新增 6 份。准备好 mathlib v4.19.0 依赖后可以按需复验。

- `python -I -S verification/kernel.py --reports-only` 静态核对清单和公理报告。
- `lake env python -I -S verification/center_check.py` 从空项目对象目录复编前两项及依赖 Factors，附两项反向测试。最终版 V81.lean 汇总前两项的 10 条报告。
- `lake env bash check.sh --extras` 或 `lake env python -I -S verification/kernel.py` 用于完整复编。第三项使用 v8 已编译的 States 及其依赖，本轮增量编译 KernelBridge、V81Bridge、Inspect81，并核验另 4 条报告。未重跑全工程和大规模数值测试。

---

# 方形环面 Laughlin 模型 · v8

先读 [七页证明稿](paper/Laughlin-v8.pdf)。第 1 页给结论，第 5 页集中审查零空间上界，第 6 页给物理约定，第 7 页给可复现的数值对照。可编辑原稿见 [Strict-v8.md](paper/Strict-v8.md)。

## 三个定理入口

- [Extension/Conclusion.lean](Extension/Conclusion.lean) 中的 `half_ground_gap` 适用于 N≥16、M=2N。零能存在，核维数至少为二，正谱非空，所有正谱点均不小于 381/2000。算子就是 v7 的 `halfFilling`。这条结论独立于解析上界。
- [Extension/Equivalence.lean](Extension/Equivalence.lean) 中的 `strict_equivalence` 适用于偶磁通 M≥32、任意粒子数 m≥2。占据数扇区与由磁边界和全纯条件定义的对称波函数一一对应，保持范数。原算子的二次型等于按无序对计数的接触型的两倍。
- [Extension/Polarized.lean](Extension/Polarized.lean) 中的 `operator_iff` 和 `operator_unique` 把二次型等式提升到算子作用。在归一化波函数上，`wave_zero_iff` 逐点刻画零态。

## 证据边界

**恰好两个零态**还用到了纸笔论证。重点审查多重碰撞处整除、固定总和纤维上商的双周期性，以及二阶 theta 系数递推。物理磁拉普拉斯到全纯空间的识别、物理面积与周期 δ 的换元也在文稿内。Lean 的物理因子定理从指定的无序对系数开始。

在项目根目录运行 `python -I -S verification/kernel.py --reports-only` 可核对已存报告和清单。独立复编和压力测试命令见 [README.md](README.md)。旧版说明在 history/，旧工作区的对象缓存和 Windows 增量脚本不覆盖 v8 扩展。
