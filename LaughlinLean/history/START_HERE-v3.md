# Laughlin 环面谱隙 · 第三次交接

请用中文继续。先看本页、README.md 和 paper/Laughlin-Torus-v2.md。先尝试证伪，独立核验后再推进。坚持不引入占位证明、新公理或跳过内核检查的声明。

## 现在的边界

物理目标为正方环面磁通 M=2N，N≥2 个玻色子，面积 4πNℓ_B²，g>0。证明或否证最低朗道能级投影接触作用 H_phys 的统一正谱隙。无量纲 H=4πℓ_B² H_phys/g。原命题仍未在 Lean 中证明。v2 是候选数学稿，文中的连续算子推导仍须独立复查。

本轮没有修改原表，也没有重做 SDP。原工程的主证明和两个独立有理数程序均已重跑。新程序 verification/digits.py 从 search/data 出发，以平衡进制提取系数，直接与 Lean 源文件比对。

- Gap.kernelAssembly 无条件证明原始 checkAssembly = true。16 块共 274 个有序元素，含 D=1 空表的形状检查。旧版 Optional/Fast.lean 只为历史比较保留。
- Gap.phi_expansion 与 Gap.contract_spec 核对第 7.1 节的多项式和清分母。Gap.four_bound 把重算、正性、复 Gram 矩阵接起来。
- Gap.gram_comparison 采用原有 Z 估计，得 0.1795 h + 0.00646 Q ≤ h₂。
- Gap.refined_comparison 换用半径平方 36 的局部矩输入，得 0.1905 h + 0.00746 Q ≤ h₂。两个比较结论都有假设。较大的数字不能直接作为已证物理谱隙引用。

## 下一步建议

1. 先读 Gap/Certified.lean 与 Gap/Refined.lean 的定理签名。构造真实的有限维局部模式 Gram 矩阵，分别对照 aux_id 和 modes。不要再把 four_id 当作抽象假设。原始表的坐标变换、正规排序和积分仍是关键。
2. 一个具体切入点是在任意有限维复内积空间上证明有限和的正规排序不等式，保留非正交模式的收缩项，再处理极限。目标是由局部 Parseval、覆盖重数及占据数界推出 Refined.lean 的 moment。这里必须用半径平方 36。
3. 另一路可从全对称齐次多项式出发构造生成元坐标，证明 (4) 对应 G 的拉回和 modes。gen_expansion 只给出生成元的正向展开。还需证明任意允许系数的覆盖、与归一化旋转基的联系，以及真实质心积分的可和性。
4. 长期任务仍包括 LLL、再生核周期化、(1) 的单收缩、(2) 的几何截断、Y 估计、本征向量和有限小系统。附录没有新增形式化结论。

复跑和精确假设见 README.md。新版日志见 logs/kernel-run.log、logs/final-run.log、logs/tail-run.log 与 MainCheck.log。history/ 中的旧说明仅用于追溯。
