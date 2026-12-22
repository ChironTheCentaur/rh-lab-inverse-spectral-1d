# Continuum and Discrete 1D Inverse Spectral Uniqueness and Quantitative Stability (Lean 4)

Author: Skyler Niedzielski ([@ChironTheCentaur](https://github.com/ChironTheCentaur)). Standalone Mathlib-only package, 2026-12-21.

> **AI disclosure.** The Lean proofs and verification scaffolding in this package were developed with AI assistance under the author's direction. Every proof in `Palomar/Solution.lean` and `InverseSpectral1D/InverseSpectralUniqueness1D.lean` is checked from scratch by the Lean 4 kernel (`#print axioms` reports strictly Lean's three standard axioms: `propext`, `Classical.choice`, `Quot.sound` — zero `sorry` in proof-bearing files, zero `native_decide`, zero custom axioms). `Palomar/Challenge.lean` is the Palomar statement file containing six deliberate `sorry` placeholders checked against `Palomar/Solution.lean`.

## Main Formalized Theorems (`Palomar/Challenge.lean` statements; proved in `Palomar/Solution.lean`)

1. **Variational Formulation of Ambarzumian's (1929) Uniqueness Conclusion** (`ambarzumian_theorem_1D`): if `q` is continuous on `[0, L]` (`L > 0`), has zero mean, and has nonnegative Neumann Rayleigh quotient on all `C¹` Neumann test functions, then `q ≡ 0` on `[0, L]`. *(The passage from equality with the free Neumann spectrum to these variational hypotheses is outside the compared result.)*
2. **Explicit Quantitative Ambarzumian `L²` Stability** (`ambarzumian_quantitative_L2_stability_1D`): for `C¹` potentials (`|q| ≤ M`, `|q'| ≤ M₁`, `|∫₀^L q| ≤ δ`, Neumann Rayleigh quotient `≥ -ε`), `∫₀^L q² ≤ M₁ √(L (1 + (M + ε) L²) (δ + ε L)) + δ² / L`.
3. **Exact Nonlinear Discrete Borg / Hochstadt Two-Spectrum Uniqueness** (`discrete_borg_two_spectrum_uniqueness`): for every `n ≥ 1` and `α ≠ 0`, matching Dirichlet and rank-1 Robin perturbed characteristic polynomials of the discrete Schrödinger matrix `schrodMatrix q n` uniquely determine `q 0, ..., q (n - 1)`.
4. **Exact Nonlinear Sharp Discrete Hochstadt–Lieberman / Hald Half-Potential Uniqueness** (`discrete_hochstadt_lieberman_half_potential_uniqueness`): for every `1 ≤ m ≤ n ≤ 2 m + 1`, knowing `q 0, ..., q (m - 1)` and `(schrodMatrix q n).charpoly` uniquely determines all `n` entries `q 0, ..., q (n - 1)`.
5. **Exact Nonlinear Discrete Symmetric Single-Spectrum Uniqueness** (`discrete_symmetric_single_spectrum_uniqueness`): for every `n ≥ 1`, mirror symmetry `q (n - 1 - j) = q j` and `(schrodMatrix q n).charpoly` uniquely determine `q 0, ..., q (n - 1)`.
6. **Sturm Real Simplicity and Strict Interlacing** (`schrodMatrix_charpoly_real_simple_interlacing`): for every `n ≥ 1`, `(schrodMatrix q n).charpoly` has `n` strictly increasing real roots at which `(schrodMatrix q (n - 1)).charpoly` strictly alternates in sign.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
