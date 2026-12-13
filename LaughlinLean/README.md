**当前版本 v8.3**　请先读 [START_HERE.md](START_HERE.md)。下文按历史版本保留。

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

# Laughlin 方形环面 · v8

[证明稿](paper/Laughlin-v8.pdf)　·　[定理与定义展开](logs/v8-inspect.log)　·　[新增公理报告](logs/v8-axioms.log)　·　[v7 证书与证明路径](history/README.md-v7)

## 可引用的结论

取方形环面、零轴向扭角、玻色子、半填充 M=2N，N≥16。命名空间为 `Gap.Torus.Period.Theta`。本版保留 v7 全部 142 个 Lean 文件的原始字节。正谱下界沿用 v7 的严格证书，未提高常数。新增定理直接使用同一个 `halfFilling`。

```lean
theorem half_ground_gap (N : ℕ) (hn : 16 ≤ N) :
    (0:ℂ) ∈ spectrum ℂ (halfFilling N hn) ∧
    2 ≤ Module.finrank ℂ (LinearMap.ker (halfFilling N hn)) ∧
    (∃ z : ℂ, z ∈ spectrum ℂ (halfFilling N hn) ∧ (381:ℝ)/2000 ≤ z.re) ∧
    ∀ z : ℂ, z ∈ spectrum ℂ (halfFilling N hn) →
      z.im = 0 ∧ (z = 0 ∨ (381:ℝ)/2000 ≤ z.re)
```

因此每个允许的有限系统确实有零能基态和正能态，二者的能量间隔至少为 0.1905。上式不依赖核维数上界。结合文稿第 5 页的解析证明，核维数恰为二。**上界尚未形式化。** 未证明无限体积算子的极限或精确首个正本征值。

## 如何追查严格等价

以下文件均在 Extension/ 内。一般等价结论适用偶磁通 M≥32、粒子数 m=n+2≥2。半填充只在构造零态及合并谱定理时使用。

| 文件 | 可检查的内容 |
|---|---|
| Reconstruction、ThetaBasis | 从整性和磁平移条件定义 IsLLL。展开再生核并用采样矩阵证明展开唯一，得到 full_expansion 与 orthonormal_cell。 |
| Wave、Onto、Slices | 湮灭振幅的置换对称、数算子、单射、切片拼接、满射、范数与两体积分。 |
| Unitary、Equivalence | Many 只规定长度、对称性、单坐标全纯磁边界。toWave 是复线性映射。strict_equivalence 给出唯一原像、胞积分范数和无序对接触型。 |
| Polarized | norm_polar 与 contact_matrix 直接验证复极化。Represents 只使用波函数与两个积分型。operator_unique 证明解唯一，operator_iff 给出它正是 U(Hx/2)，wave_zero_iff 把碰撞判据写为归一化波函数上的等价。 |
| Factors、Magnetic、States | 构造 R、C 两个不同质心因子，验证每个磁乘子和碰撞条件，在指定总和下保证相对乘积非零。two_states 得出线性无关。 |
| Conclusion | 单轨道全占据态证明算子非零。限制到像空间后无核，因此正谱非空。half_ground_gap 合并各结论。 |

使用无量纲坐标 z 和胞测度 d²z/π。v7 的 H 对双湮灭平方积分，无额外 1/2。无序粒子对接触型使用 m(m−1)/2。物理面积归一的周期 δ、每对耦合 g>0、磁长 b>0 时，物理能量等于 v7 能量乘 g/(4πb²)。物理模型与全纯模型之间的识别及面积换元见文稿第 6 页。`physical_factor` 验证给定无序对系数 g/(2πb²) 后的标量等式。

## 独立复验

本次用 Linux x86-64、Lean 4.19.0 和 mathlib v4.19.0 的官方依赖缓存，直接调用 lean 逐模块生成项目对象，内存占用较大的整数块串行处理。本版共 156 份 Lean 源文件，含两个检查入口及两个可选文件。主入口 226 项和可选入口 2 项报告与旧版一致。V8.lean 新增 35 项公理报告。逐文件记录见 [v8-build.log](logs/v8-build.log)。项目检查的声明仅使用 propext、Classical.choice、Quot.sound。压缩包不含工具链、依赖缓存和项目对象。本次未在全新联网环境整套运行下方 Lake 安装流程。

第一条命令仅核对清单、源码和现存报告，不调用 Lean。其后三条用于准备依赖并从临时空对象目录按依赖顺序复编，需能获取 mathlib 和相应缓存。

```bash
python -I -S verification/kernel.py --reports-only
lake update
lake exe cache get
lake env python -I -S verification/kernel.py
```

若希望保留本地对象以执行变异测试，完成依赖准备后改用下方命令。默认串行，早期版本的报告和工作区配置仅供追溯。大整数证书可能耗时较长。

```bash
lake env bash check.sh --extras
lake env python -I -S verification/mutations.py
```

## 压力测试

下列数值程序在 Python 3.12、NumPy 2.3.5、SciPy 1.17.0、mpmath 1.3.0 环境中运行。block32 约需 5 GiB 空闲内存。数值程序应使用正常的 Python 环境，以便导入第三方包。

```bash
OPENBLAS_NUM_THREADS=1 python verification/contact_stress.py
python verification/collision_probe.py
OPENBLAS_NUM_THREADS=4 python verification/block32.py
for f in digits negative torus_audit verify_gap fock_exact rotation_probe channel_probe fold_probe theta_probe
do
  python -I -S "verification/$f.py" || exit 1
done
```

| 输出 | 检验对象与结果 |
|---|---|
| [v8-contact.log](logs/v8-contact.log) | 独立配对矩阵与实空间置换求和相符。N=2…6 半填充全动量分块数值对角化，低于 10⁻⁹ 的各有两个，位于 0、N 动量扇区。N=4 时，漏掉二倍电荷的第二支得到 76 个，错计异轨道权重得到 0 个。 |
| 同上 | 80 位精度的独立 theta 表示检查 N=2、3、16、17、24 的边界、交换、二阶碰撞和质心独立性。采用奇 theta 平方与 Fourier 奇偶基，测试点有限。 |
| [v8-collision.log](logs/v8-collision.log) | 105 位精度直接使用 Lean 的 R、C 公式。固定总和为 0、c 时行列式非零。三粒子同步分裂，距离加倍的振幅比趋于 64，故意少一个一次因子则趋于 32。对两粒子作相反虚周期平移后，两种相对乘积的比值不变。该检验只覆盖所构造的态。 |
| [v8-block.log](logs/v8-block.log) | M=32、粒子数 5、总动量 11 的 11,781 维完整块，H²−0.1905H−0.00746D†D 加 10⁻¹⁰ I 后通过双精度 Cholesky。D 对应连续两次配对。此处未达半填充，未给出严格舍入误差界。 |
| [v8-mutations.log](logs/v8-mutations.log) | 原证明均通过。把无序对因子 2 改成 1、半周期改为三分之一、竖向指数反号、两次使用同一个质心态，原证明均失败。该测试只验证当前证明能检出这些改动。 |
| [v8-regression.log](logs/v8-regression.log) | 重跑旧版九组整数、算符和几何检验。 |

小系统对角化和大系统显式波函数代入用于发现约定与实现错误。N≥16 的统一谱界来自 Lean 定理，未对整个半填充大矩阵作数值对角化。历史文档中的旧常数与待办事项请按对应版本理解。
