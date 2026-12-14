# Square-Torus Laughlin Model Spectral Gap — Lean 4 Formalization (v8.3)

[![DOI](https://zenodo.org/badge/github/1494759749.svg)](https://doi.org/10.5281/zenodo.25147273)

- **Concept DOI (all versions)**: https://doi.org/10.5281/zenodo.25147273
- **Version 8.3.0 DOI**: https://doi.org/10.5281/zenodo.25147274

A machine-checked Lean 4 (`v4.19.0` + `mathlib v4.19.0`) formalization of a uniform spectral gap for the bosonic half-filling Laughlin contact interaction on a square magnetic torus across all particle numbers $N \ge 2$.

> **中文入口**：请先阅读 [`LaughlinLean/START_HERE.md`](LaughlinLean/START_HERE.md)、[`LaughlinLean/paper/Laughlin-v8.3.md`](LaughlinLean/paper/Laughlin-v8.3.md) 以及内核展开签名 [`LaughlinLean/logs/v83-inspect.log`](LaughlinLean/logs/v83-inspect.log)。

---

## Main Theorem (`Proof83/AllSizes.lean`)

In [`LaughlinLean/Proof83/AllSizes.lean`](LaughlinLean/Proof83/AllSizes.lean), the top-level theorem `Gap.Torus.Period.FiniteSquare.square_torus_gap` proves:

```lean
Gap.Torus.Period.FiniteSquare.square_torus_gap :
  ∃ c, 0 < c ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ (g b : ℝ), 0 < g → 0 < b →
      0 ∈ energies N g b ∧
      (energies N g b).Finite ∧
      (∀ e ∈ energies N g b, e.im = 0 ∧ 0 ≤ e.re) ∧
      ∃ Δ, IsLeast (positiveRe N g b) Δ ∧ c * (g / b ^ 2) ≤ Δ
```

That is, there exists a uniform constant $c > 0$ valid for all $N \ge 2$, coupling $g > 0$, and magnetic length $b > 0$ such that:
- zero energy lies in the spectrum (`0 ∈ energies N g b`);
- the spectrum is a finite subset of the nonnegative real numbers;
- a least positive eigenvalue $\Delta$ exists and satisfies $\Delta \ge c\, g / b^2$.

For $N \ge 16$, `large_iff` identifies the spectrum with the explicit large-system bound giving the constant $381 / (8000\pi)$ (dimensionless lower bound $381 / 2000$ in `Gap.Torus.Period.Theta.half_filling_gap`). The uniform constant $c > 0$ covering all $N \ge 2$ (combining $2 \le N \le 15$ with $N \ge 16$) is existential and not numerically evaluated here.

---

## Scope & Current Boundaries

For transparent auditing, the exact mathematical scope formalized in Lean is:
- **Included**: zero extra twist angle, symmetric-gauge $C^2$ magnetic sections satisfying the second-order magnetic Laplacian equation $\mathrm{lap}\, f = 2 f$ (`Proof83/Square.lean`, `Green.lean`, `Bottom.lean`), bosonic symmetric many-body wavefunctions (`many`), weak eigenvalues of the diagonal-restriction contact form relative to the physical norm (`eigen`, `energies`), finite-dimensional orthogonal compression (`Tile.lean`, `Spectral.lean`), small-system positivity ($2 \le N \le 15$) combined with the large-system lower bound ($N \ge 16$) (`Uniform.lean`, `Witness.lean`, `AllSizes.lean`).
- **Not yet formalized in Lean**: unbounded self-adjoint magnetic Laplacian domains and spectral projections on $L^2$, arbitrary magnetic twist angles, exact kernel dimension $= 2$ for small systems ($2 \le N \le 15$), and an explicit numerical value of $c$ for $2 \le N \le 15$.

All unfolded definitions and theorem signatures produced directly by Lean are recorded in [`LaughlinLean/logs/v83-inspect.log`](LaughlinLean/logs/v83-inspect.log).

---

## Independent Verification

All original archive files under [`LaughlinLean/`](LaughlinLean/) are preserved byte-for-byte with their integrity manifest [`LaughlinLean/SHA256SUMS`](LaughlinLean/SHA256SUMS) (307 files).

**Toolchain**: `leanprover/lean4:v4.19.0` and `mathlib4` `v4.19.0`.

1. **Static manifest & report check** (no Lean required):
   ```bash
   cd LaughlinLean
   python -I -S verification/kernel.py --reports-only
   ```
2. **Prepare Lean/Mathlib cache**:
   ```bash
   cd LaughlinLean
   lake update
   lake exe cache get
   ```
3. **Full from-scratch Lean kernel rebuild & axiom audit** (189 `.lean` files, 340 `#print axioms` checks; standard axioms `[propext, Classical.choice, Quot.sound]` only, zero `sorry`):
   ```bash
   lake env python -I -S verification/kernel.py
   ```
4. **v8.3 incremental fresh-dir recheck & 4 negative mutation tests**:
   ```bash
   lake build V82
   lake env python -I -S verification/recheck83.py
   lake build V83
   lake env python -I -S verification/reject83.py
   ```

---

## Repository Layout

- [`LaughlinLean/START_HERE.md`](LaughlinLean/START_HERE.md) — v8.3 entry guide (Chinese)
- [`LaughlinLean/paper/`](LaughlinLean/paper/) — Proof notes & manuscript (`Laughlin-v8.pdf`, `Laughlin-v8.3.md`, `Laughlin-v8.2.md`, `Laughlin-v8.1*.md`, `Strict-v8.md`, `Laughlin-Torus-v2.pdf`)
- [`LaughlinLean/Gap/`](LaughlinLean/Gap/) & [`LaughlinLean/Gap.lean`](LaughlinLean/Gap.lean) — Core certified arithmetic, Fock space, Landau channels, and Theta-function large-system spectral gap (226 axiom reports)
- [`LaughlinLean/Extension/`](LaughlinLean/Extension/), `V8*.lean` — Strict wavefunction equivalence and center-of-mass structure
- [`LaughlinLean/Proof82/`](LaughlinLean/Proof82/), `V82.lean` — v8.2 physical magnetic-gap bridge and finite-prefix descent
- [`LaughlinLean/Proof83/`](LaughlinLean/Proof83/), `V83.lean` — v8.3 all-sizes ($N \ge 2$) square-torus spectral gap (12 modules, 38 axiom reports)
- [`LaughlinLean/verification/`](LaughlinLean/verification/) — Kernel rebuild, axiom inspection, negative mutation tests, and numerical probes
- [`LaughlinLean/SHA256SUMS`](LaughlinLean/SHA256SUMS) — SHA-256 manifest for all 307 shipped project files

---

## License

- Lean formalization code and verification scripts: **Apache License 2.0** (see [`LICENSE`](LICENSE)).
- Proof notes and paper documents under `LaughlinLean/paper/`: **CC-BY-4.0**.

---

## Companion Analytic Work (Separate Track, Non-Lean)

A separate repository hosts our analytic research manuscript and zero-dependency exact rational verification certificates for **ordered double collisions** ($\mathcal{D}^* \mathcal{D} \ge 1/50$, sharpened to $0.02137614759$) and a strengthened single-contact lower bound ($g = 0.483$, $\gamma = 0.039$) on arbitrary flat magnetic tori with arbitrary twist phases and excess magnetic flux $M = 2n + p$:

- **Repository**: https://github.com/spqlife/laughlin-double-collision-gap
- **Concept DOI**: https://doi.org/10.5281/zenodo.25191636 (`v10.25.0`: https://doi.org/10.5281/zenodo.25191637)

*(Kept strictly separate from this repository so that the Lean 4 kernel-verified scope of `v8.3` remains self-contained and unambiguous.)*
