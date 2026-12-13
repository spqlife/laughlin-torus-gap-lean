# 方形环面 Laughlin 模型 v8.2

先读 [中文证明稿](paper/Laughlin-v8.2.md)，再看 [Lean 真实签名和定义](logs/v82-inspect.log) 与 [25 条公理报告](logs/v82-axioms.log)。

1. [Quotients.lean](Proof82/Quotients.lean) 证明 `regular_quotients`，从实际核向量得到 v8.1 所需的正则商。对所有 N≥16，`half_kernel_eq_two` 无附加假设地给出核维数恰为二，`half_exact_ground_gap` 合并原正谱结论。
2. [Descent.lean](Proof82/Descent.lean) 的 `factor` 是新的解析核心，使用双零、一般位置的两个独立约束和 [Pair.lean](Proof82/Pair.lean) 的两变量插值，避开多重碰撞点除法。依赖关系可从 [V82.lean](V82.lean) 倒查。
3. [MagneticGap.lean](Proof82/MagneticGap.lean) 的 `magnetic_ground_gap` 从一阶磁方程和物理测度的对角接触型出发，得到正谱非空以及 N≥16 的显式下界 381/(8000π) · g/ℓ_B²。
4. [FinitePrefix.lean](Proof82/FinitePrefix.lean) 对任意有限正谱前缀给出统一常数。小系统的具体模型、二阶磁拉普拉斯到一阶方程的算子论、一般扭角仍在形式化范围之外。详见证明稿第 5 节。

## 复验

在此目录使用 Lean v4.19.0 与 mathlib v4.19.0。主图的整数算术文件较耗内存，建议顺序复编。包内不含二进制对象、工具链和 mathlib 缓存。

- 纯静态检查用 `python -I -S verification/kernel.py --reports-only`。
- 配好依赖后用 `lake env python -I -S verification/kernel.py` 从空项目对象目录逐模块复编，已接入 v8.2。
- 若已经在本项目准备好 v8.1 对象，可用 `lake env python -I -S verification/recheck82.py`。它在独立临时目录重编 11 个新增模块、V82 和 Inspect82。使用 Lake 缓存时先确保 `lake build V8 V81Bridge` 完成。
- 本轮实测记录见 [新图复编日志](logs/v82-recheck.log)。[README.md](README.md) 及 [上版交接](history/START_HERE-v8.1.md) 保留旧版背景，旧版的未完成事项以本页为准。旧 check.sh 未接入新版，请使用上述 Python 脚本。

未修改旧有 Lean 源文件。新增 11 个证明模块、V82 和 Inspect82。除交接资料外，更新了 lakefile.toml、verification/kernel.py 和校验清单。
