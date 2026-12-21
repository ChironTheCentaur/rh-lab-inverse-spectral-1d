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

public import InverseSpectral1D

/-!
# Solution: Continuum & Discrete 1D Inverse Spectral Uniqueness and Quantitative Stability

Proves all six challenge statements in `Palomar.Challenge` by delegating to
`InverseSpectral1D.InverseSpectralUniqueness1D`.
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

theorem ambarzumian_theorem_1D {L : ℝ} (hL : 0 < L) {q : ℝ → ℝ}
    (hq : ContinuousOn q (Icc 0 L))
    (hmean : ∫ x in (0 : ℝ)..L, q x = 0)
    (hrayleigh : ∀ u u' : ℝ → ℝ,
      (∀ x ∈ Icc 0 L, HasDerivAt u (u' x) x) →
      ContinuousOn u' (Icc 0 L) →
      u' 0 = 0 → u' L = 0 →
      0 ≤ ∫ x in (0 : ℝ)..L, ((u' x) ^ 2 + q x * (u x) ^ 2)) :
    ∀ x ∈ Icc (0 : ℝ) L, q x = 0 :=
  InverseSpectral1D.ambarzumian_theorem_1D hL hq hmean hrayleigh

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
      M₁ * Real.sqrt (L * (1 + (M + ε) * L ^ 2) * (δ + ε * L)) + δ ^ 2 / L :=
  InverseSpectral1D.ambarzumian_quantitative_L2_stability_1D
    hL hM hM₁ hε hq hq_deriv hq'_cont hq_bd hq'_bd hmean hrayleigh

theorem discrete_borg_two_spectrum_uniqueness {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ≠ 0)
    {q q' : ℕ → ℝ}
    (hDir : (schrodMatrix q n).charpoly = (schrodMatrix q' n).charpoly)
    (hRob : (schrodMatrix q n).charpoly + C α * (schrodMatrix q (n - 1)).charpoly =
      (schrodMatrix q' n).charpoly + C α * (schrodMatrix q' (n - 1)).charpoly) :
    ∀ j < n, q j = q' j :=
  InverseSpectral1D.discrete_borg_two_spectrum_uniqueness hn hα hDir hRob

theorem discrete_hochstadt_lieberman_half_potential_uniqueness {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hn_le : n ≤ 2 * m + 1)
    {q q' : ℕ → ℝ}
    (hhalf : ∀ j < m, q j = q' j)
    (hDir : (schrodMatrix q n).charpoly = (schrodMatrix q' n).charpoly) :
    ∀ j < n, q j = q' j :=
  InverseSpectral1D.discrete_hochstadt_lieberman_half_potential_uniqueness hm hmn hn_le hhalf hDir

theorem discrete_symmetric_single_spectrum_uniqueness {n : ℕ} (hn : 1 ≤ n)
    {q q' : ℕ → ℝ}
    (hsym : ∀ j < n, q (n - 1 - j) = q j)
    (hsym' : ∀ j < n, q' (n - 1 - j) = q' j)
    (hDir : (schrodMatrix q n).charpoly = (schrodMatrix q' n).charpoly) :
    ∀ j < n, q j = q' j :=
  InverseSpectral1D.discrete_symmetric_single_spectrum_uniqueness hn hsym hsym' hDir

theorem schrodMatrix_charpoly_real_simple_interlacing (q : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∃ r : Fin n → ℝ, StrictMono r ∧
      (∀ j : Fin n, (schrodMatrix q n).charpoly.eval (r j) = 0) ∧
      (∀ j : Fin n,
        0 < (-1 : ℝ) ^ (n - 1 - j.val) * (schrodMatrix q (n - 1)).charpoly.eval (r j)) := by
  have h := InverseSpectral1D.schrodPoly_real_simple_interlacing q n hn
  have h1 : InverseSpectral1D.schrodPoly q n = (schrodMatrix q n).charpoly :=
    (InverseSpectral1D.schrodMatrix_charpoly_eq_schrodPoly q n).symm
  have h2 : InverseSpectral1D.schrodPoly q (n - 1) = (schrodMatrix q (n - 1)).charpoly :=
    (InverseSpectral1D.schrodMatrix_charpoly_eq_schrodPoly q (n - 1)).symm
  rw [h1, h2] at h
  exact h

end InverseSpectral1DChallenge
