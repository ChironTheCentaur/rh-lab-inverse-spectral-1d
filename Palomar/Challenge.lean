/-
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Challenge: Continuum & Discrete 1D Inverse Spectral Uniqueness and Quantitative Stability

Self-contained Mathlib-only definitions and six challenge theorems for 1D inverse spectral theory
of Sturm–Liouville and symmetric tridiagonal discrete Schrödinger (Jacobi) operators:

1. `InverseSpectral1DChallenge.ambarzumian_theorem_1D`:
   Variational formulation of Ambarzumian's (1929) uniqueness conclusion on `[0, L]`: a continuous
   potential `q` with zero mean and nonnegative Neumann Rayleigh quotient vanishes identically on
   `[0, L]` (the passage from free Neumann spectral data to these variational hypotheses is outside
   the compared declaration).
2. `InverseSpectral1DChallenge.ambarzumian_quantitative_L2_stability_1D`:
   explicit `O((δ + ε)^{1/4})` `L²` quantitative stability of the variational Ambarzumian uniqueness
   conclusion for `C¹` potentials on `[0, L]`.
3. `InverseSpectral1DChallenge.discrete_borg_two_spectrum_uniqueness`:
   exact nonlinear discrete Borg / Hochstadt (1974) two-spectrum uniqueness (`∀ n ≥ 1`, `α ≠ 0`):
   matching Dirichlet and rank-1 Robin perturbed characteristic polynomials of `schrodMatrix q n`
   uniquely determine `q 0, ..., q (n - 1)`.
4. `InverseSpectral1DChallenge.discrete_hochstadt_lieberman_half_potential_uniqueness`:
   exact nonlinear sharp discrete Hochstadt–Lieberman / Hald half-potential uniqueness
   (`∀ 1 ≤ m, m ≤ n ≤ 2 m + 1`): knowing `q 0, ..., q (m - 1)` and the single Dirichlet
   characteristic polynomial uniquely determines `q 0, ..., q (n - 1)`.
5. `InverseSpectral1DChallenge.discrete_symmetric_single_spectrum_uniqueness`:
   exact nonlinear discrete symmetric single-spectrum uniqueness (`∀ n ≥ 1`): mirror symmetry
   `q (n - 1 - j) = q j` and the single Dirichlet characteristic polynomial uniquely determine `q`.
6. `InverseSpectral1DChallenge.schrodMatrix_charpoly_real_simple_interlacing`:
   strict real simplicity and Sturm interlacing of the roots of `(schrodMatrix q n).charpoly`
   and `(schrodMatrix q (n - 1)).charpoly` for every `n ≥ 1`.
-/

set_option autoImplicit false

@[expose] public section

open Set MeasureTheory Polynomial

namespace InverseSpectral1DChallenge

/-- The `n × n` real symmetric tridiagonal discrete 1D Schrödinger / Jacobi operator
`(H_q ψ)_i = ψ_{i-1} + q_i ψ_i + ψ_{i+1}` with diagonal potential `q : ℕ → ℝ` and
unit off-diagonal couplings `1`. -/
def schrodMatrix (q : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j then q i.val
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
    else 0

/-- **Variational Formulation of Ambarzumian's (1929) Uniqueness Conclusion:** if `q` is continuous
on `[0, L]` (`L > 0`), has zero mean, and has nonnegative Neumann Rayleigh quotient on all `C¹`
test functions `u` with `u'(0) = u'(L) = 0`, then `q ≡ 0` on `[0, L]`. (The passage from equality
with the free Neumann spectrum to these variational hypotheses is outside this declaration.) -/
theorem ambarzumian_theorem_1D {L : ℝ} (hL : 0 < L) {q : ℝ → ℝ}
    (hq : ContinuousOn q (Icc 0 L))
    (hmean : ∫ x in (0 : ℝ)..L, q x = 0)
    (hrayleigh : ∀ u u' : ℝ → ℝ,
      (∀ x ∈ Icc 0 L, HasDerivAt u (u' x) x) →
      ContinuousOn u' (Icc 0 L) →
      u' 0 = 0 → u' L = 0 →
      0 ≤ ∫ x in (0 : ℝ)..L, ((u' x) ^ 2 + q x * (u x) ^ 2)) :
    ∀ x ∈ Icc (0 : ℝ) L, q x = 0 := by
  sorry

/-- **Explicit Quantitative Ambarzumian `L²` Stability:** for `C¹` potentials on `[0, L]`
satisfying `|q| ≤ M`, `|q'| ≤ M₁`, `|∫₀^L q| ≤ δ`, and Neumann Rayleigh quotient bounded below
by `-ε`, the `L²` norm satisfies `∫₀^L q² ≤ M₁ √(L (1 + (M + ε) L²) (δ + ε L)) + δ² / L`. -/
theorem ambarzumian_quantitative_L2_stability_1D {L M M₁ δ ε : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hM₁ : 0 ≤ M₁) (hε : 0 ≤ ε)
    {q q' : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 L))
    (hq_deriv : ∀ x ∈ Icc (0 : ℝ) L, HasDerivAt q (q' x) x)
    (hq'_cont : ContinuousOn q' (Icc 0 L))
    (hq_bd : ∀ x ∈ Icc (0 : ℝ) L, |q x| ≤ M)
    (hq'_bd : ∀ x ∈ Icc (0 : ℝ) L, |q' x| ≤ M₁)
    (hmean : |∫ x in (0 : ℝ)..L, q x| ≤ δ)
    (hrayleigh : ∀ u u' : ℝ → ℝ,
      (∀ x ∈ Icc 0 L, HasDerivAt u (u' x) x) →
      ContinuousOn u' (Icc 0 L) →
      u' 0 = 0 → u' L = 0 →
      -ε * ∫ x in (0 : ℝ)..L, (u x) ^ 2 ≤
        ∫ x in (0 : ℝ)..L, ((u' x) ^ 2 + q x * (u x) ^ 2)) :
    ∫ x in (0 : ℝ)..L, (q x) ^ 2 ≤
      M₁ * Real.sqrt (L * (1 + (M + ε) * L ^ 2) * (δ + ε * L)) + δ ^ 2 / L := by
  sorry

/-- **Exact Nonlinear Discrete Borg Two-Spectrum Uniqueness (`∀ n ≥ 1`, `α ≠ 0`):** matching
Dirichlet characteristic polynomial `(schrodMatrix q n).charpoly` and rank-1 Robin boundary
perturbed characteristic polynomial `P_n + α P_{n-1}` uniquely determine `q 0, ..., q (n - 1)`. -/
theorem discrete_borg_two_spectrum_uniqueness {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ≠ 0)
    {q q' : ℕ → ℝ}
    (hDir : (schrodMatrix q n).charpoly = (schrodMatrix q' n).charpoly)
    (hRob : (schrodMatrix q n).charpoly + C α * (schrodMatrix q (n - 1)).charpoly =
      (schrodMatrix q' n).charpoly + C α * (schrodMatrix q' (n - 1)).charpoly) :
    ∀ j < n, q j = q' j := by
  sorry

/-- **Exact Nonlinear Sharp Discrete Hochstadt–Lieberman Half-Potential Uniqueness:** for every
`1 ≤ m ≤ n ≤ 2 m + 1`, knowing the left-half entries `q 0, ..., q (m - 1)` and the single
Dirichlet characteristic polynomial `(schrodMatrix q n).charpoly` uniquely determines all `n`
entries `q 0, ..., q (n - 1)`. -/
theorem discrete_hochstadt_lieberman_half_potential_uniqueness {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hn_le : n ≤ 2 * m + 1)
    {q q' : ℕ → ℝ}
    (hhalf : ∀ j < m, q j = q' j)
    (hDir : (schrodMatrix q n).charpoly = (schrodMatrix q' n).charpoly) :
    ∀ j < n, q j = q' j := by
  sorry

/-- **Exact Nonlinear Discrete Symmetric Single-Spectrum Uniqueness (`∀ n ≥ 1`):** mirror
symmetry `q (n - 1 - j) = q j` and the single Dirichlet characteristic polynomial
`(schrodMatrix q n).charpoly` uniquely determine `q 0, ..., q (n - 1)`. -/
theorem discrete_symmetric_single_spectrum_uniqueness {n : ℕ} (hn : 1 ≤ n)
    {q q' : ℕ → ℝ}
    (hsym : ∀ j < n, q (n - 1 - j) = q j)
    (hsym' : ∀ j < n, q' (n - 1 - j) = q' j)
    (hDir : (schrodMatrix q n).charpoly = (schrodMatrix q' n).charpoly) :
    ∀ j < n, q j = q' j := by
  sorry

/-- **Sturm Real Simplicity and Strict Interlacing (`∀ n ≥ 1`):** for every discrete Schrödinger
potential `q : ℕ → ℝ` and every `n ≥ 1`, `(schrodMatrix q n).charpoly` has `n` strictly
increasing real roots `r 0 < ... < r (n - 1)` at which `(schrodMatrix q (n - 1)).charpoly`
strictly alternates in sign. -/
theorem schrodMatrix_charpoly_real_simple_interlacing (q : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∃ r : Fin n → ℝ, StrictMono r ∧
      (∀ j : Fin n, (schrodMatrix q n).charpoly.eval (r j) = 0) ∧
      (∀ j : Fin n,
        0 < (-1 : ℝ) ^ (n - 1 - j.val) * (schrodMatrix q (n - 1)).charpoly.eval (r j)) := by
  sorry

end InverseSpectral1DChallenge
