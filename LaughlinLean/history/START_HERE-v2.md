# 二维环面玻色 Laughlin 统一谱隙 · 交接入口

## 给接手者

请用中文继续研究。先读 `paper/Laughlin-Torus-v2.md`、`README.md`、`Gap/Comparison.lean`，再看 `Gap/Assemble.lean`。请先主动尝试证伪，再推进一个实质步骤。不要把条件性 Lean 定理或浮点结果当成原命题的证明。无需从头重做 SDP 搜索。

原题为正方形环面上 $N\ge2$ 个玻色子，磁通 $2N$，面积 $4\pi N\ell_B^2$，$g>0$。求证或否证最低朗道能级投影的两体接触作用 $H_N=gP\sum_{i<j}\delta(x_i-x_j)P$ 有 $\Delta_N\ge c g/\ell_B^2$，$c>0$ 独立于 $N$。允许使用二维 Laughlin 零空间。

## 结论边界

最新数学稿 v2 提出更强的候选定理。正方环面磁通 $M\ge32$，任意有限粒子数，按 $g/(4\pi\ell_B^2)$ 归一化后 $H^2\ge0.145H$。原题显式范围为 $N\ge16$，有限小系统以有限维性补入。该证明经过六路同模型复核，没有外部同行审查，尚未全篇 Lean 化。旧稿放在 history，仅供追溯。新版附录 A 中无对数损失的分子上界独立于谱隙，方差修正的推论仍依赖主证明。

Lean 4.19.0 与对应 mathlib 已跑通部分形式化。主入口不依赖 native_decide。四张辅助矩阵、十六个四体表的非负性、三体系数及无限尾、组合引理和条件性常数合并已通过内核检查。四体表来自原始数据的逐项匹配在 Optional/Fast.lean 依赖 Lean.ofReduceBool，Optional/Sample.lean 仅对 D=0 做了纯内核匹配。请区分表的正性、重算和物理解释这三层。主定理 Gap.comparison 仍以两个表示等式、可和性、场与积分估计等为输入。

## 建议下一步

优先考虑把四体匹配分块缓存后交给内核，并证明与文稿第 7.1 节的多项式提取公式等价。也可独立推进复 Gram 矩阵到实二次型正泛函的表示引理，为 aux_id、four_id 提供接口。更长期需构造环面 LLL 与求值场，证明正规排序、质心积分、局部矩估计及本征态实例化。每步请运行 Lean 并记录 #print axioms。若有误差请明确指出，不要新增公理绕过。

## 文件与复跑

- `paper/` 为 v2 完整 PDF 和 Markdown，`history/` 为初稿。
- 根目录为可直接使用的 Lean 工程。依赖安装、文件说明及尚缺的证明见 `README.md`。不包含 Lean 二进制、mathlib 依赖缓存或编译对象。根目录两份 .log 是先前 Lean 核验记录。
- 从本目录执行 `python -I -S verification/verify_gap.py` 与 `python -I -S verification/torus_audit.py`。两者只需 Python 3.9+ 标准库。另有 `python verification/raw_check.py`，需要 NumPy，仅作浮点压力测试。打包时重跑结果在 `logs/`。
- `tools/` 用于重建 Lean 见证。另附的 `search/` 是最初搜索记录。在该子目录执行 `python gen.py` 可由已存的 fix3663.npz 生成原始整数表，结果与 data 文件一致。仅需重做搜索时才在副本中执行 `python fix.py 3 6 6 3`，需要 NumPy、CVXPY 和求解器，会覆盖同名浮点结果，且新解未必逐位相同。
- `SHA256SUMS` 记录各文件校验值。包中没有聊天全量记录，所有继续研究所需的主要成果均按文件组织。
