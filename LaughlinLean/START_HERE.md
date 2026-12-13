# 方形环面 Laughlin 模型 v8.3

先读 [中文证明说明](paper/Laughlin-v8.3.md)，再对照 [Lean 展开的定义与签名](logs/v83-inspect.log)。旧版的未完成项以本页为准。

## 总定理

[AllSizes.lean](Proof83/AllSizes.lean) 中的 `Gap.Torus.Period.FiniteSquare.square_torus_gap` 给出一个同时适用于所有 N≥2、g>0、磁长 b>0 的常数 c>0。零能存在，谱是非负实数的有限集，最小正能量存在且至少为 c g/b²。对 N≥16 可用 381/(8000π)，对全体 N 的共同常数尚未数值化。

- [模型](Proof83/Square.lean) 使用零附加扭角、对称规范下的 C² 磁截面和二阶磁方程。周期 δ 按对角限制型定义，谱用该型相对物理范数的弱本征值定义。
- [Green 公式](Proof83/Green.lean) 和 [最低能级](Proof83/Bottom.lean) 把二阶方程接到一阶方程。[Lift.lean](Proof83/Lift.lean) 处理小周期并构造非零解。
- [积分倍数](Proof83/Tile.lean) 和 [谱的对应](Proof83/Spectral.lean) 保留短周期约束，使用有限维正交压缩。[Uniform.lean](Proof83/Uniform.lean) 合并 2≤N≤15 的有限正谱和旧版大系统下界。[Witness.lean](Proof83/Witness.lean) 与总定理文件给出零能和正谱非空的见证。
- 大系统下界的旧证明可沿 [v8.2 入口](history/START_HERE-v8.2.md)、[v8 稿](paper/Laughlin-v8.pdf) 和 [v7 说明](history/README.md-v7) 倒查。旧入口的相对链接按项目根目录解释。

尚未在 Lean 内建立 L² 无界自伴磁拉普拉斯的定义域与谱投影，也未形式化任意扭角。小系统核维恰为二未用到。建议首次独立审计从物理定义对应和旧谱下界的全量复编开始。

## 复验

在工程根目录运行。使用 Lean 和 mathlib v4.19.0。压缩包不含编译对象和依赖缓存。新环境可先执行 `lake update` 与 `lake exe cache get` 准备依赖。

1. 静态检查用 `python -I -S verification/kernel.py --reports-only`，只核对清单、源码和已有公理报告。
2. 全量检查用 `lake env python -I -S verification/kernel.py`。建议在干净解压目录顺序复编，整数算术模块较耗内存。
3. 若只复编新增模块，先执行 `lake build V82`，再执行 `lake env python -I -S verification/recheck83.py`。本轮复用旧依赖，从空临时目录编译新增的 12 个证明模块与两个入口。见 [复编日志](logs/v83-recheck.log) 和 [38 条公理报告](logs/v83-axioms.log)。
4. 反向测试先执行 `lake build V83`，再执行 `lake env python -I -S verification/reject83.py`。见 [四项测试结果](logs/v83-negative.log)。旧版 check.sh 不覆盖新模块。
