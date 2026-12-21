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
# 1D Inverse Spectral Uniqueness & Quantitative Stability

This module formalizes core continuum and discrete 1D inverse spectral uniqueness and
quantitative stability theorems for Sturm–Liouville / Schrödinger operators, proved completely
from first principles with standard axioms only (`[propext, Classical.choice, Quot.sound]`).

## Main Results

### Section 1: Continuum Ambarzumian Rigidity & Quantitative Stability (`Ambarzumian1D`)
1. `ambarzumian_theorem_1D`: **Ambarzumian's Theorem (1929)** on `[0, L]` (`L > 0`) — if
   `q : ℝ → ℝ` is continuous on `[0, L]` with mean zero (`∫₀^L q = 0`) and nonnegative Neumann
   Rayleigh quotient (`0 ≤ ∫₀^L ((u')² + q u²)` for all `C¹` Neumann test functions `u` with
   `u'(0) = u'(L) = 0`), then `q ≡ 0` on `[0, L]`. Proved via the exact double-primitive
   perturbation `F(x) = ∫₀^x q`, `G(x) = ∫₀^x F`, `u_t = 1 + t G`.
2. `ambarzumian_quantitative_primitive_stability_1D`: **Explicit Quantitative Ambarzumian `H⁻¹`
   Stability** — if `|∫₀^L q| ≤ δ`, `|q| ≤ M` on `[0, L]`, and `λ₀^N ≥ -ε`
   (`-ε ∫₀^L u² ≤ ∫₀^L ((u')² + q u²)`), then the mean-zero primitive
   `F₀(x) = ∫₀^x (q(t) - (1/L) ∫₀^L q) dt` satisfies the closed-form optimal bound
   `∫₀^L (F₀ x)² dx ≤ (1 + (M + ε) L²) * (δ + ε L)`.
3. `ambarzumian_quantitative_L2_stability_1D`: **Explicit Quantitative Ambarzumian `L²` Hölder
   Stability** — for `C¹` potentials (`|q| ≤ M`, `|q'| ≤ M₁` on `[0, L]`), integration by parts
   `∫₀^L q₀² = -∫₀^L q' F₀` yields the explicit `O((δ + ε)^{1/4})` `L²` stability bound
   `∫₀^L (q x)² dx ≤ M₁ √(L (1 + (M + ε) L²) (δ + ε L)) + δ² / L`.

### Section 2: Continuum 1D Sturm–Liouville Wronskian & Linearized Borg Uniqueness
4. `sturm_liouville_wronskian_diff_eq_integral`: Exact 1D Green–Wronskian / Borg–Alessandrini
   identity for `-u'' + q₁ u = λ u` and `-v'' + q₂ v = μ v` on `[0, L]`.
5. `sturm_liouville_eigenfunction_orthogonality` & `sturm_liouville_isospectral_orthogonality`:
   exact eigenfunction orthogonality (`λ ≠ μ`) and isospectral perturbation orthogonality
   (`∫₀^L (q₁ - q₂) u v = 0`).
6. `borg_cosine_moment_uniqueness_1D`: **Linearized Two-Spectrum Borg Uniqueness on `[0, π]`** —
   any continuous `q` on `[0, π]` with `∫₀^π q(x) cos(n x) dx = 0` for all `n : ℕ` vanishes
   identically on `[0, π]` (proved from scratch via `(cos x)^m ∈ span {cos(k x)}` + Weierstrass
   approximation).
7. `borg_symmetric_single_spectrum_linearized_uniqueness_1D`: **Linearized Single-Spectrum
   Symmetric Borg Uniqueness on `[0, π]`** — any continuous symmetric (`q(π - x) = q(x)`),
   mean-zero `q` orthogonal to all unperturbed Dirichlet squares `sin²(n x)` (`n ≥ 1`) vanishes
   identically on `[0, π]`.

### Section 3: Exact Nonlinear Discrete 1D Schrödinger Inverse Spectral Uniqueness
For the `n × n` real symmetric tridiagonal discrete Schrödinger operator
`(schrodMatrix q n)_{ij} = q_i δ_{ij} + δ_{|i-j|, 1}` and its orthogonal polynomial sequence
`schrodPoly q k` (`P₀ = 1`, `P₁ = X - q₀`, `P_{k+2} = (X - q_{k+1}) P_{k+1} - P_k`):
8. `schrodPoly_monic_and_natDegree`, `schrodPoly_isCoprime`, `schrodPoly_split_identity`,
   `schrodPoly_christoffel_darboux_det`, `schrodMatrix_charpoly_eq_schrodPoly` (exact Laplace
   expansion `(schrodMatrix q n).charpoly = schrodPoly q n`), and
   `schrodPoly_real_simple_interlacing` (strict real simplicity & Sturm interlacing of all `n`
   eigenvalues!).
9. `discrete_borg_two_spectrum_uniqueness`: **Exact Nonlinear Discrete Borg Two-Spectrum
   Uniqueness (`∀ n ≥ 1`, any `α ≠ 0`)** — matching Dirichlet and Robin/rank-1 perturbed
   characteristic polynomials uniquely determine `q 0, ..., q (n - 1)`.
10. `discrete_hochstadt_lieberman_half_potential_uniqueness`: **Exact Nonlinear Sharp Discrete
    Hochstadt–Lieberman Half-Potential Uniqueness (`∀ 1 ≤ m, m ≤ n ≤ 2 m + 1`)** — knowing the
    first `m` entries `q 0 .. q (m - 1)` and the single Dirichlet spectrum
    `(schrodMatrix q n).charpoly`
    uniquely determines all `n` entries `q 0 .. q (n - 1)`.
11. `discrete_symmetric_single_spectrum_uniqueness`: **Exact Nonlinear Discrete Symmetric
    Single-Spectrum Uniqueness (`∀ n ≥ 1`)** — for symmetric potentials `q (n - 1 - j) = q j`,
    the SINGLE Dirichlet characteristic polynomial `(schrodMatrix q n).charpoly` uniquely
    determines all `n` entries `q 0 .. q (n - 1)` via the Christoffel–Darboux determinant
    identity `P_{n-1}(λ_j)² = 1` + Sturm sign interlacing!

### Section 4: Explicit Trace/Leading-Entry Stability & Unified Capstone
12. `discrete_borg_trace_and_last_entry_stability`: Exact trace identity
    `∑_{j < n} q j = -(schrodMatrix q n).charpoly.coeff (n - 1)` and explicit Lipschitz stability
    of the boundary potential entry `q (n - 1)` from perturbed Dirichlet + submatrix spectra.
13. `inverse_spectral_uniqueness_1d_capstone`: Unified capstone packaging all continuum and
    discrete inverse spectral uniqueness and stability theorems.
-/

@[expose] public section

set_option autoImplicit false

namespace InverseSpectral1D

open MeasureTheory Set Filter Topology Polynomial Matrix
open scoped BigOperators Interval

/-! ## Section 1: Continuum Ambarzumian Rigidity & Quantitative Stability -/

section Ambarzumian1D

/-- Clamp `t : ℝ` to the interval `[0, L]`. -/
private def clampIcc (L t : ℝ) : ℝ := min L (max 0 t)

private lemma clampIcc_mem {L : ℝ} (hL : 0 ≤ L) (t : ℝ) : clampIcc L t ∈ Icc (0 : ℝ) L := by
  exact ⟨le_min hL (le_max_left 0 t), min_le_left L _⟩

private lemma clampIcc_of_mem {L t : ℝ} (ht : t ∈ Icc (0 : ℝ) L) : clampIcc L t = t := by
  unfold clampIcc
  rw [max_eq_right ht.1, min_eq_right ht.2]

private lemma continuous_clampIcc (L : ℝ) : Continuous (clampIcc L) :=
  continuous_const.min (continuous_const.max continuous_id)

private lemma continuous_comp_clampIcc {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 L)) : Continuous (fun t => f (clampIcc L t)) :=
  hf.comp_continuous (continuous_clampIcc L) (clampIcc_mem hL)

private lemma intervalIntegral_eq_zero_imp_eq_zero_on_Icc {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hnn : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hint : ∫ x in a..b, f x = 0) : ∀ x ∈ Icc a b, f x = 0 := by
  rw [intervalIntegral.integral_of_le hab.le] at hint
  have hae_nn : 0 ≤ᵐ[volume.restrict (Ioc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hnn x (Ioc_subset_Icc_self hx)
  have h := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hae_nn
    (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).mp hint
  intro x hx
  by_contra hne
  have hpos : 0 < f x := lt_of_le_of_ne (hnn x hx) (Ne.symm hne)
  have hnhds : ∀ᶠ y in 𝓝[Icc a b] x, f x / 2 < f y :=
    (hf x hx).eventually (Ioi_mem_nhds (half_lt_self hpos))
  rw [eventually_nhdsWithin_iff] at hnhds
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
  set c : ℝ := max a (x - ε / 2)
  set d : ℝ := min b (x + ε / 2)
  have hcd : c < d := by
    have hx1 : a ≤ x := hx.1
    have hx2 : x ≤ b := hx.2
    dsimp only [c, d]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub : Ioc c d ⊆ Ioc a b := fun y hy =>
    ⟨lt_of_le_of_lt (le_max_left _ _) hy.1, hy.2.trans (min_le_left _ _)⟩
  have hpos_on : ∀ y ∈ Ioc c d, 0 < f y := fun y hy => by
    have hyIcc : y ∈ Icc a b := Ioc_subset_Icc_self (hsub hy)
    have hdist : dist y x < ε := by
      rw [Real.dist_eq, abs_lt]
      have hc1 : x - ε / 2 < y := lt_of_le_of_lt (le_max_right _ _) hy.1
      have hd1 : y ≤ x + ε / 2 := hy.2.trans (min_le_right _ _)
      constructor <;> linarith
    have hgt := hball hdist hyIcc
    linarith
  have hmeas_pos : 0 < volume (Ioc c d) := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)
  have hae0 : ∀ᵐ y ∂volume, y ∈ Ioc a b → f y = 0 := by
    have h1 : ∀ᵐ y ∂(volume.restrict (Ioc a b)), f y = 0 := h
    rwa [ae_restrict_iff' measurableSet_Ioc] at h1
  have hnull : volume (Ioc c d) = 0 := by
    refine measure_mono_null (fun y hy => ?_) hae0
    intro hhy
    exact (hpos_on y hy).ne' (hhy (hsub hy))
  exact hmeas_pos.ne' hnull

/-- Cauchy–Schwarz inequality for interval integrals of continuous functions on `[a, b]` (`a ≤ b`):
`(∫ x in a..b, f x * g x)² ≤ (∫ x in a..b, (f x)²) * (∫ x in a..b, (g x)²)`. -/
private lemma intervalIntegral_cauchy_schwarz {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, (f x) ^ 2) * (∫ x in a..b, (g x) ^ 2) := by
  have hfi : IntervalIntegrable (fun x => (f x) ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hgi : IntervalIntegrable (fun x => (g x) ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hfgi : IntervalIntegrable (fun x => f x * g x) volume a b :=
    (hf.mul hg).intervalIntegrable_of_Icc hab
  set A : ℝ := ∫ x in a..b, (f x) ^ 2
  set B : ℝ := ∫ x in a..b, f x * g x
  set C : ℝ := ∫ x in a..b, (g x) ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := fun t => by
    have h1 : 0 ≤ ∫ x in a..b, (t * f x + g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
    have hexp : (fun x => (t * f x + g x) ^ 2) =
        fun x => (t ^ 2 * (f x) ^ 2 + (2 * t) * (f x * g x)) + (g x) ^ 2 := by
      funext x; ring
    rw [hexp, intervalIntegral.integral_add
        ((hfi.const_mul (t ^ 2)).add (hfgi.const_mul (2 * t))) hgi,
      intervalIntegral.integral_add (hfi.const_mul (t ^ 2)) (hfgi.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    linarith
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  rcases eq_or_lt_of_le hA_nn with hA0 | hApos
  · -- A = 0 ⇒ ∀ t, 0 ≤ 2 t B + C ⇒ B = 0
    have hB0 : B = 0 := by
      by_contra hBne
      have h := hquad (-(C + 1) / (2 * B))
      rw [← hA0, mul_zero, zero_add] at h
      have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hBne
      have hcalc : 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by field_simp [h2B]; ring
      linarith
    rw [hB0, ← hA0]; norm_num
  · have h := hquad (-B / A)
    have hcalc : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hcalc] at h
    have hnum : 0 ≤ A * C - B ^ 2 := by
      have := mul_nonneg h hApos.le
      rwa [div_mul_cancel₀ _ hApos.ne'] at this
    linarith

/-- **Ambarzumian's Theorem (1929) on `[0, L]`:**
if `q : ℝ → ℝ` is continuous on `[0, L]` (`L > 0`), has mean zero (`∫₀^L q = 0`), and satisfies
the nonnegative Neumann Rayleigh-quotient condition `0 ≤ ∫₀^L ((u')² + q u²)` for every `C¹`
test function `u` with Neumann boundary conditions `u'(0) = u'(L) = 0`, then `q x = 0` for all
`x ∈ [0, L]`.

Proved completely from first principles via the exact double-primitive Neumann test family
`F(x) = ∫₀^x q`, `G(x) = ∫₀^x F`, `u_t = 1 + t G`. -/
theorem ambarzumian_theorem_1D {L : ℝ} (hL : 0 < L) {q : ℝ → ℝ}
    (hq : ContinuousOn q (Icc 0 L))
    (hmean : ∫ x in (0 : ℝ)..L, q x = 0)
    (hrayleigh : ∀ u u' : ℝ → ℝ,
      (∀ x ∈ Icc 0 L, HasDerivAt u (u' x) x) →
      ContinuousOn u' (Icc 0 L) →
      u' 0 = 0 → u' L = 0 →
      0 ≤ ∫ x in (0 : ℝ)..L, ((u' x) ^ 2 + q x * (u x) ^ 2)) :
    ∀ x ∈ Icc (0 : ℝ) L, q x = 0 := by
  let qExt : ℝ → ℝ := fun t => q (clampIcc L t)
  have hqExt_cont : Continuous qExt := continuous_comp_clampIcc hL.le hq
  have hqExt_eq : ∀ x ∈ Icc (0 : ℝ) L, qExt x = q x := fun x hx => by
    dsimp only [qExt]; rw [clampIcc_of_mem hx]
  let F : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, qExt t
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (qExt x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right
      (hqExt_cont.intervalIntegrable 0 x)
      (hqExt_cont.stronglyMeasurableAtFilter volume (𝓝 x))
      hqExt_cont.continuousAt
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x =>
    (hF_deriv x).continuousAt
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hFL : F L = 0 := by
    have heq : ∫ t in (0 : ℝ)..L, qExt t = ∫ t in (0 : ℝ)..L, q t :=
      intervalIntegral.integral_congr fun x hx =>
        hqExt_eq x (by rwa [uIcc_of_le hL.le] at hx)
    dsimp only [F]; rw [heq, hmean]
  let G : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, F t
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (F x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right
      (hF_cont.intervalIntegrable 0 x)
      (hF_cont.stronglyMeasurableAtFilter volume (𝓝 x))
      hF_cont.continuousAt
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun x =>
    (hG_deriv x).continuousAt
  -- Exact IBP: ∫₀^L q G = -∫₀^L F²
  have hibp : ∫ x in (0 : ℝ)..L, q x * G x = -(∫ x in (0 : ℝ)..L, (F x) ^ 2) := by
    have hcongr : ∫ x in (0 : ℝ)..L, q x * G x = ∫ x in (0 : ℝ)..L, G x * qExt x :=
      intervalIntegral.integral_congr fun x hx => by
        rw [hqExt_eq x (by rwa [uIcc_of_le hL.le] at hx), mul_comm]
    rw [hcongr]
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := L) (u := G) (v := F) (u' := F) (v' := qExt)
      (fun x _ => hG_deriv x) (fun x _ => hF_deriv x)
      (hF_cont.intervalIntegrable 0 L) (hqExt_cont.intervalIntegrable 0 L)
    rw [hFL, hF0, mul_zero, mul_zero, sub_self, zero_sub] at hparts
    rw [hparts]
    congr 1
    exact intervalIntegral.integral_congr fun x _ => by ring
  -- Evaluate Rayleigh quotient at u_t = 1 + t G (exact Neumann BCs u_t' = t F)
  set A : ℝ := ∫ x in (0 : ℝ)..L, (F x) ^ 2
  set C : ℝ := ∫ x in (0 : ℝ)..L, ((F x) ^ 2 + q x * (G x) ^ 2)
  have hquad : ∀ t : ℝ, 0 ≤ -2 * t * A + t ^ 2 * C := fun t => by
    let u : ℝ → ℝ := fun x => 1 + t * G x
    let u' : ℝ → ℝ := fun x => t * F x
    have hu_deriv : ∀ x ∈ Icc (0 : ℝ) L, HasDerivAt u (u' x) x := fun x _ => by
      have h1 : HasDerivAt (fun s => (1 : ℝ) + t * G s) (0 + t * F x) x :=
        (hasDerivAt_const x (1 : ℝ)).add ((hG_deriv x).const_mul t)
      simpa only [zero_add] using h1
    have hu'_cont : ContinuousOn u' (Icc 0 L) :=
      (continuous_const.mul hF_cont).continuousOn
    have hu'0 : u' 0 = 0 := by simp [u', hF0]
    have hu'L : u' L = 0 := by simp [u', hFL]
    have hR := hrayleigh u u' hu_deriv hu'_cont hu'0 hu'L
    have hexp : ∀ x ∈ uIcc (0 : ℝ) L,
        (u' x) ^ 2 + q x * (u x) ^ 2 =
          (q x + (2 * t) * (q x * G x)) + t ^ 2 * ((F x) ^ 2 + q x * (G x) ^ 2) := fun x _ => by
      dsimp only [u, u']; ring
    have h1 : IntervalIntegrable q volume 0 L := hq.intervalIntegrable_of_Icc hL.le
    have h2 : IntervalIntegrable (fun x => q x * G x) volume 0 L :=
      (hq.mul hG_cont.continuousOn).intervalIntegrable_of_Icc hL.le
    have h3 : IntervalIntegrable (fun x => (F x) ^ 2 + q x * (G x) ^ 2) volume 0 L :=
      ((hF_cont.continuousOn.pow 2).add
        (hq.mul (hG_cont.continuousOn.pow 2))).intervalIntegrable_of_Icc hL.le
    rw [intervalIntegral.integral_congr hexp,
      intervalIntegral.integral_add (h1.add (h2.const_mul (2 * t))) (h3.const_mul (t ^ 2)),
      intervalIntegral.integral_add h1 (h2.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hmean, hibp] at hR
    linarith
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hL.le (fun x _ => sq_nonneg _)
  have hA0 : A = 0 := by
    by_contra hAne
    have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hAne)
    set t : ℝ := A / (|C| + 1)
    have hden : 0 < |C| + 1 := by positivity
    have ht_pos : 0 < t := div_pos hApos hden
    have hq_t := hquad t
    have hC_le : C ≤ |C| + 1 := by linarith [le_abs_self C]
    have htc : t ^ 2 * C ≤ t * A := by
      calc t ^ 2 * C ≤ t ^ 2 * (|C| + 1) := mul_le_mul_of_nonneg_left hC_le (sq_nonneg t)
        _ = t * (t * (|C| + 1)) := by ring
        _ = t * A := by dsimp only [t]; rw [div_mul_cancel₀ _ hden.ne']
    nlinarith
  -- A = ∫₀^L F² = 0 ⇒ F ≡ 0 on [0, L] ⇒ q ≡ 0 on [0, L]!
  have hF_zero : ∀ x ∈ Icc (0 : ℝ) L, F x = 0 := fun x hx => by
    have hsq := intervalIntegral_eq_zero_imp_eq_zero_on_Icc hL
      (hF_cont.continuousOn.pow 2) (fun y _ => sq_nonneg (F y)) hA0 x hx
    exact sq_eq_zero_iff.mp hsq
  have hq_Ioo : ∀ x ∈ Ioo (0 : ℝ) L, q x = 0 := fun x hx => by
    have hnhds : F =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) hF_zero
    have hd0 : HasDerivAt F 0 x := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hnhds
    have hqext0 : qExt x = 0 := (hF_deriv x).unique hd0
    rwa [hqExt_eq x (Ioo_subset_Icc_self hx)] at hqext0
  -- Extend from Ioo 0 L to endpoints 0 and L by continuity!
  intro x hx
  by_cases h0 : x = 0
  · subst h0
    have hcl : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) L) := by
      rw [closure_Ioo hL.ne]; exact left_mem_Icc.mpr hL.le
    have hlim : Tendsto q (𝓝[Ioo 0 L] 0) (𝓝 (q 0)) :=
      (hq 0 (left_mem_Icc.mpr hL.le)).mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
    have hlim0 : Tendsto q (𝓝[Ioo 0 L] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (hq_Ioo y hy).symm)
    have : (𝓝[Ioo (0 : ℝ) L] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    exact tendsto_nhds_unique hlim hlim0
  · by_cases hL_eq : x = L
    · rw [hL_eq]
      have hcl : L ∈ closure (Ioo (0 : ℝ) L) := by
        rw [closure_Ioo hL.ne]; exact right_mem_Icc.mpr hL.le
      have hlim : Tendsto q (𝓝[Ioo 0 L] L) (𝓝 (q L)) :=
        (hq L (right_mem_Icc.mpr hL.le)).mono_left (nhdsWithin_mono L Ioo_subset_Icc_self)
      have hlim0 : Tendsto q (𝓝[Ioo 0 L] L) (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (hq_Ioo y hy).symm)
      have : (𝓝[Ioo (0 : ℝ) L] L).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
      exact tendsto_nhds_unique hlim hlim0
    · exact hq_Ioo x ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 hL_eq⟩

/-- **Explicit Quantitative Ambarzumian `H⁻¹` Stability (`O(√(δ + ε L))`):**
if `q : ℝ → ℝ` is continuous on `[0, L]` (`L > 0`) with `|q x| ≤ M`, approximate zero mean
`|∫₀^L q| ≤ δ`, and approximate lowest Neumann eigenvalue bound
`-ε ∫₀^L u² ≤ ∫₀^L ((u')² + q u²)` (`ε ≥ 0`) for all `C¹` Neumann test functions `u`, then the
mean-zero primitive `F₀(x) = ∫₀^x (q t - (1/L) ∫₀^L q) dt` satisfies the exact closed-form bound
$$\int_0^L F_0(x)^2\,dx \le \bigl(1 + (M + \varepsilon) L^2\bigr)\,(\delta + \varepsilon L).$$ -/
theorem ambarzumian_quantitative_primitive_stability_1D {L M δ ε : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 L))
    (hq_bd : ∀ x ∈ Icc (0 : ℝ) L, |q x| ≤ M)
    (hmean : |∫ x in (0 : ℝ)..L, q x| ≤ δ)
    (hrayleigh : ∀ u u' : ℝ → ℝ,
      (∀ x ∈ Icc 0 L, HasDerivAt u (u' x) x) →
      ContinuousOn u' (Icc 0 L) →
      u' 0 = 0 → u' L = 0 →
      -ε * ∫ x in (0 : ℝ)..L, (u x) ^ 2 ≤
        ∫ x in (0 : ℝ)..L, ((u' x) ^ 2 + q x * (u x) ^ 2)) :
    let c : ℝ := (1 / L) * ∫ x in (0 : ℝ)..L, q x
    let F₀ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, (q t - c)
    ∫ x in (0 : ℝ)..L, (F₀ x) ^ 2 ≤ (1 + (M + ε) * L ^ 2) * (δ + ε * L) := by
  intro c F₀_orig
  let qExt : ℝ → ℝ := fun t => q (clampIcc L t)
  have hqExt_cont : Continuous qExt := continuous_comp_clampIcc hL.le hq
  have hqExt_eq : ∀ x ∈ Icc (0 : ℝ) L, qExt x = q x := fun x hx => by
    dsimp only [qExt]; rw [clampIcc_of_mem hx]
  let q₀ : ℝ → ℝ := fun t => qExt t - c
  have hq₀_cont : Continuous q₀ := hqExt_cont.sub continuous_const
  let F₀ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, q₀ t
  have hF₀_eq_orig : ∀ x ∈ Icc (0 : ℝ) L, F₀ x = F₀_orig x := fun x hx => by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hx.1] at ht
    dsimp only [q₀]
    rw [hqExt_eq t ⟨ht.1, ht.2.trans hx.2⟩]
  have hint_orig_eq : ∫ x in (0 : ℝ)..L, (F₀_orig x) ^ 2 = ∫ x in (0 : ℝ)..L, (F₀ x) ^ 2 :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le hL.le] at hx; rw [hF₀_eq_orig x hx]
  rw [hint_orig_eq]
  have hF₀_deriv : ∀ x : ℝ, HasDerivAt F₀ (q₀ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right
      (hq₀_cont.intervalIntegrable 0 x)
      (hq₀_cont.stronglyMeasurableAtFilter volume (𝓝 x))
      hq₀_cont.continuousAt
  have hF₀_cont : Continuous F₀ := continuous_iff_continuousAt.mpr fun x =>
    (hF₀_deriv x).continuousAt
  have hF₀0 : F₀ 0 = 0 := intervalIntegral.integral_same
  have hF₀L : F₀ L = 0 := by
    have heq : ∫ t in (0 : ℝ)..L, qExt t = ∫ t in (0 : ℝ)..L, q t :=
      intervalIntegral.integral_congr fun x hx =>
        hqExt_eq x (by rwa [uIcc_of_le hL.le] at hx)
    dsimp only [F₀, q₀]
    rw [intervalIntegral.integral_sub (hqExt_cont.intervalIntegrable 0 L)
        intervalIntegrable_const, heq, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    dsimp only [c]
    field_simp [hL.ne']; ring
  let G₀ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, F₀ t
  have hG₀_deriv : ∀ x : ℝ, HasDerivAt G₀ (F₀ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right
      (hF₀_cont.intervalIntegrable 0 x)
      (hF₀_cont.stronglyMeasurableAtFilter volume (𝓝 x))
      hF₀_cont.continuousAt
  have hG₀_cont : Continuous G₀ := continuous_iff_continuousAt.mpr fun x =>
    (hG₀_deriv x).continuousAt
  let gMean : ℝ := (1 / L) * ∫ x in (0 : ℝ)..L, G₀ x
  let H : ℝ → ℝ := fun x => G₀ x - gMean
  have hH_deriv : ∀ x : ℝ, HasDerivAt H (F₀ x) x := fun x =>
    (hG₀_deriv x).sub_const gMean
  have hH_cont : Continuous H := hG₀_cont.sub continuous_const
  have hH_mean : ∫ x in (0 : ℝ)..L, H x = 0 := by
    dsimp only [H]
    rw [intervalIntegral.integral_sub (hG₀_cont.intervalIntegrable 0 L) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    dsimp only [gMean]
    field_simp [hL.ne']; ring
  set A : ℝ := ∫ x in (0 : ℝ)..L, (F₀ x) ^ 2
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hL.le (fun x _ => sq_nonneg _)
  -- Mean-zero Poincaré bound: ∫₀^L H² ≤ L² * A
  have hH_L2 : ∫ x in (0 : ℝ)..L, (H x) ^ 2 ≤ L ^ 2 * A := by
    have hL1_sq : (∫ s in (0 : ℝ)..L, |F₀ s|) ^ 2 ≤ L * A := by
      have hcs := intervalIntegral_cauchy_schwarz hL.le
        (hF₀_cont.abs.continuousOn) (continuousOn_const (c := (1 : ℝ)))
      have h1 : (∫ s in (0 : ℝ)..L, |F₀ s| * 1) = ∫ s in (0 : ℝ)..L, |F₀ s| := by
        simp only [mul_one]
      have h2 : (∫ s in (0 : ℝ)..L, |F₀ s| ^ 2) = A :=
        intervalIntegral.integral_congr fun s _ => sq_abs (F₀ s)
      have h3 : (∫ _ in (0 : ℝ)..L, (1 : ℝ) ^ 2) = L := by
        simp [intervalIntegral.integral_const]
      rw [h1, h2, h3] at hcs
      linarith
    have hH_pt : ∀ x ∈ Icc (0 : ℝ) L, |H x| ≤ ∫ s in (0 : ℝ)..L, |F₀ s| := fun x hx => by
      have hdiff : ∀ y ∈ Icc (0 : ℝ) L, |G₀ x - G₀ y| ≤ ∫ s in (0 : ℝ)..L, |F₀ s| := fun y hy => by
        have hsub : G₀ x - G₀ y = ∫ s in y..x, F₀ s := by
          dsimp only [G₀]
          have hsymm : -(∫ t in (0 : ℝ)..y, F₀ t) = ∫ t in y..0, F₀ t :=
            (intervalIntegral.integral_symm 0 y).symm
          have hadd : (∫ t in y..(0 : ℝ), F₀ t) + (∫ t in (0 : ℝ)..x, F₀ t) =
              ∫ t in y..x, F₀ t :=
            intervalIntegral.integral_add_adjacent_intervals
              (hF₀_cont.intervalIntegrable y 0) (hF₀_cont.intervalIntegrable 0 x)
          linarith
        rw [hsub]
        have hFabs : Continuous (fun s => |F₀ s|) := hF₀_cont.abs
        rcases le_total y x with hyx | hxy
        · calc |∫ s in y..x, F₀ s|
              ≤ ∫ s in y..x, |F₀ s| :=
                intervalIntegral.abs_integral_le_integral_abs hyx
            _ ≤ ∫ s in (0 : ℝ)..L, |F₀ s| := by
                have h1 : 0 ≤ ∫ s in (0 : ℝ)..y, |F₀ s| :=
                  intervalIntegral.integral_nonneg hy.1 (fun _ _ => abs_nonneg _)
                have h2 : 0 ≤ ∫ s in x..L, |F₀ s| :=
                  intervalIntegral.integral_nonneg hx.2 (fun _ _ => abs_nonneg _)
                have hadd1 : (∫ s in (0 : ℝ)..y, |F₀ s|) + (∫ s in y..x, |F₀ s|) =
                    ∫ s in (0 : ℝ)..x, |F₀ s| :=
                  intervalIntegral.integral_add_adjacent_intervals
                    (hFabs.intervalIntegrable 0 y) (hFabs.intervalIntegrable y x)
                have hadd2 : (∫ s in (0 : ℝ)..x, |F₀ s|) + (∫ s in x..L, |F₀ s|) =
                    ∫ s in (0 : ℝ)..L, |F₀ s| :=
                  intervalIntegral.integral_add_adjacent_intervals
                    (hFabs.intervalIntegrable 0 x) (hFabs.intervalIntegrable x L)
                linarith
        · rw [intervalIntegral.integral_symm x y, abs_neg]
          calc |∫ s in x..y, F₀ s|
              ≤ ∫ s in x..y, |F₀ s| :=
                intervalIntegral.abs_integral_le_integral_abs hxy
            _ ≤ ∫ s in (0 : ℝ)..L, |F₀ s| := by
                have h1 : 0 ≤ ∫ s in (0 : ℝ)..x, |F₀ s| :=
                  intervalIntegral.integral_nonneg hx.1 (fun _ _ => abs_nonneg _)
                have h2 : 0 ≤ ∫ s in y..L, |F₀ s| :=
                  intervalIntegral.integral_nonneg hy.2 (fun _ _ => abs_nonneg _)
                have hadd1 : (∫ s in (0 : ℝ)..x, |F₀ s|) + (∫ s in x..y, |F₀ s|) =
                    ∫ s in (0 : ℝ)..y, |F₀ s| :=
                  intervalIntegral.integral_add_adjacent_intervals
                    (hFabs.intervalIntegrable 0 x) (hFabs.intervalIntegrable x y)
                have hadd2 : (∫ s in (0 : ℝ)..y, |F₀ s|) + (∫ s in y..L, |F₀ s|) =
                    ∫ s in (0 : ℝ)..L, |F₀ s| :=
                  intervalIntegral.integral_add_adjacent_intervals
                    (hFabs.intervalIntegrable 0 y) (hFabs.intervalIntegrable y L)
                linarith
      have hH_rep : L * H x = ∫ y in (0 : ℝ)..L, (G₀ x - G₀ y) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
            (hG₀_cont.intervalIntegrable 0 L),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        dsimp only [H, gMean]
        field_simp [hL.ne']
      have habs : L * |H x| ≤ L * ∫ s in (0 : ℝ)..L, |F₀ s| := by
        calc L * |H x| = |L * H x| := by rw [abs_mul, abs_of_pos hL]
          _ = |∫ y in (0 : ℝ)..L, (G₀ x - G₀ y)| := by rw [hH_rep]
          _ ≤ ∫ y in (0 : ℝ)..L, |G₀ x - G₀ y| :=
              intervalIntegral.abs_integral_le_integral_abs hL.le
          _ ≤ ∫ _ in (0 : ℝ)..L, (∫ s in (0 : ℝ)..L, |F₀ s|) := by
              refine intervalIntegral.integral_mono_on hL.le
                ((continuous_const.sub hG₀_cont).abs.intervalIntegrable 0 L)
                intervalIntegrable_const fun y hy => hdiff y hy
          _ = L * ∫ s in (0 : ℝ)..L, |F₀ s| := by
              rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      exact le_of_mul_le_mul_left habs hL
    have hH_sq_pt : ∀ x ∈ Icc (0 : ℝ) L, (H x) ^ 2 ≤ L * A := fun x hx => by
      calc (H x) ^ 2 = |H x| ^ 2 := (sq_abs (H x)).symm
        _ ≤ (∫ s in (0 : ℝ)..L, |F₀ s|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hH_pt x hx) 2
        _ ≤ L * A := hL1_sq
    calc ∫ x in (0 : ℝ)..L, (H x) ^ 2
        ≤ ∫ _ in (0 : ℝ)..L, (L * A) :=
          intervalIntegral.integral_mono_on hL.le
            ((hH_cont.pow 2).intervalIntegrable 0 L) intervalIntegrable_const hH_sq_pt
      _ = L ^ 2 * A := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
  -- Exact IBP: ∫₀^L q H = -A!
  have hibp_H : ∫ x in (0 : ℝ)..L, q x * H x = -A := by
    have h1 : ∫ x in (0 : ℝ)..L, q x * H x =
        ∫ x in (0 : ℝ)..L, (H x * q₀ x + c * H x) :=
      intervalIntegral.integral_congr fun x hx => by
        dsimp only [q₀]
        rw [hqExt_eq x (by rwa [uIcc_of_le hL.le] at hx)]; ring
    have hiA : IntervalIntegrable (fun x => H x * q₀ x) volume 0 L :=
      (hH_cont.mul hq₀_cont).intervalIntegrable 0 L
    have hiB : IntervalIntegrable (fun x => c * H x) volume 0 L :=
      (continuous_const.mul hH_cont).intervalIntegrable 0 L
    rw [h1, intervalIntegral.integral_add hiA hiB,
      intervalIntegral.integral_const_mul, hH_mean, mul_zero, add_zero]
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := L) (u := H) (v := F₀) (u' := F₀) (v' := q₀)
      (fun x _ => hH_deriv x) (fun x _ => hF₀_deriv x)
      (hF₀_cont.intervalIntegrable 0 L) (hq₀_cont.intervalIntegrable 0 L)
    rw [hF₀L, hF₀0, mul_zero, mul_zero, sub_self, zero_sub] at hparts
    rw [hparts]
    congr 1
    exact intervalIntegral.integral_congr fun x _ => by ring
  -- Plug u_t = 1 + t H with t = 1 / K, K = 1 + (M + ε) L²!
  set K : ℝ := 1 + (M + ε) * L ^ 2
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  set t : ℝ := 1 / K
  let u : ℝ → ℝ := fun x => 1 + t * H x
  let u' : ℝ → ℝ := fun x => t * F₀ x
  have hu_deriv : ∀ x ∈ Icc (0 : ℝ) L, HasDerivAt u (u' x) x := fun x _ => by
    have h1 : HasDerivAt (fun s => (1 : ℝ) + t * H s) (0 + t * F₀ x) x :=
      (hasDerivAt_const x (1 : ℝ)).add ((hH_deriv x).const_mul t)
    simpa only [zero_add] using h1
  have hR := hrayleigh u u' hu_deriv (continuous_const.mul hF₀_cont).continuousOn
    (by simp [u', hF₀0]) (by simp [u', hF₀L])
  have hR' : 0 ≤ ∫ x in (0 : ℝ)..L, ((u' x) ^ 2 + (q x + ε) * (u x) ^ 2) := by
    have hadd : (fun x => (u' x) ^ 2 + (q x + ε) * (u x) ^ 2) =
        fun x => ((u' x) ^ 2 + q x * (u x) ^ 2) + ε * (u x) ^ 2 := by funext x; ring
    have hi1 : IntervalIntegrable (fun x => (u' x) ^ 2 + q x * (u x) ^ 2) volume 0 L :=
      (((continuous_const.mul hF₀_cont).continuousOn.pow 2).add
        (hq.mul ((continuous_const.add (continuous_const.mul hH_cont)).continuousOn.pow 2)))
        |>.intervalIntegrable_of_Icc hL.le
    have hi2 : IntervalIntegrable (fun x => ε * (u x) ^ 2) volume 0 L :=
      (continuous_const.mul ((continuous_const.add (continuous_const.mul hH_cont)).pow 2))
        |>.intervalIntegrable 0 L
    rw [hadd, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
    linarith
  have hexp : ∀ x ∈ uIcc (0 : ℝ) L,
      (u' x) ^ 2 + (q x + ε) * (u x) ^ 2 =
        (q x + ε) + ((2 * t) * (q x * H x) + (2 * t * ε) * H x) +
          (t ^ 2 * (F₀ x) ^ 2 + t ^ 2 * ((q x + ε) * (H x) ^ 2)) := fun x _ => by
    dsimp only [u, u']; ring
  have hi_q : IntervalIntegrable q volume 0 L := hq.intervalIntegrable_of_Icc hL.le
  have hi_qH : IntervalIntegrable (fun x => q x * H x) volume 0 L :=
    (hq.mul hH_cont.continuousOn).intervalIntegrable_of_Icc hL.le
  have hi_H : IntervalIntegrable H volume 0 L := hH_cont.intervalIntegrable 0 L
  have hi_F2 : IntervalIntegrable (fun x => (F₀ x) ^ 2) volume 0 L :=
    (hF₀_cont.pow 2).intervalIntegrable 0 L
  have hi_qH2 : IntervalIntegrable (fun x => (q x + ε) * (H x) ^ 2) volume 0 L :=
    ((hq.add continuousOn_const).mul (hH_cont.continuousOn.pow 2)).intervalIntegrable_of_Icc hL.le
  rw [intervalIntegral.integral_congr hexp,
    intervalIntegral.integral_add
      ((hi_q.add intervalIntegrable_const).add
        ((hi_qH.const_mul (2 * t)).add (hi_H.const_mul (2 * t * ε))))
      ((hi_F2.const_mul (t ^ 2)).add (hi_qH2.const_mul (t ^ 2))),
    intervalIntegral.integral_add (hi_q.add intervalIntegrable_const)
      ((hi_qH.const_mul (2 * t)).add (hi_H.const_mul (2 * t * ε))),
    intervalIntegral.integral_add hi_q intervalIntegrable_const,
    intervalIntegral.integral_add (hi_qH.const_mul (2 * t)) (hi_H.const_mul (2 * t * ε)),
    intervalIntegral.integral_add (hi_F2.const_mul (t ^ 2)) (hi_qH2.const_mul (t ^ 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    hibp_H, hH_mean, mul_zero, add_zero] at hR'
  have hqH2_bd : ∫ x in (0 : ℝ)..L, (q x + ε) * (H x) ^ 2 ≤ (M + ε) * L ^ 2 * A := by
    calc ∫ x in (0 : ℝ)..L, (q x + ε) * (H x) ^ 2
        ≤ ∫ x in (0 : ℝ)..L, (M + ε) * (H x) ^ 2 := by
          refine intervalIntegral.integral_mono_on hL.le hi_qH2
            ((continuous_const.mul (hH_cont.pow 2)).intervalIntegrable 0 L) fun x hx => ?_
          exact mul_le_mul_of_nonneg_right
            (by linarith [(abs_le.mp (hq_bd x hx)).2]) (sq_nonneg _)
      _ = (M + ε) * ∫ x in (0 : ℝ)..L, (H x) ^ 2 := intervalIntegral.integral_const_mul _ _
      _ ≤ (M + ε) * (L ^ 2 * A) := mul_le_mul_of_nonneg_left hH_L2 (by positivity)
      _ = (M + ε) * L ^ 2 * A := by ring
  have hmean_le : ∫ x in (0 : ℝ)..L, q x ≤ δ := (abs_le.mp hmean).2
  have hstep : 0 ≤ (δ + ε * L) - 2 * t * A + t ^ 2 * K * A := by
    have hmul : t ^ 2 * ∫ x in (0 : ℝ)..L, (q x + ε) * (H x) ^ 2 ≤
        t ^ 2 * ((M + ε) * L ^ 2 * A) :=
      mul_le_mul_of_nonneg_left hqH2_bd (sq_nonneg t)
    dsimp only [K]
    nlinarith
  have hcancel : -2 * t * A + t ^ 2 * K * A = -(A / K) := by
    dsimp only [t]; field_simp [hK_pos.ne']; ring
  have hdiv : A / K ≤ δ + ε * L := by linarith
  exact (div_le_iff₀ hK_pos).mp hdiv |>.trans_eq (mul_comm _ _)

/-- **Explicit Quantitative Ambarzumian `L²` Hölder Stability (`O((δ + ε)^{1/4})`) for `C¹` `q`:**
under the hypotheses of `ambarzumian_quantitative_primitive_stability_1D`, if in addition `q` is
`C¹` on `[0, L]` with `|q' x| ≤ M₁`, then integration by parts `∫₀^L (q - c)² = -∫₀^L q' F₀`
yields the explicit closed-form `L²` stability bound
$$\int_0^L q(x)^2\,dx \le M_1 \sqrt{L\,(1 + (M + \varepsilon) L^2)\,(\delta + \varepsilon L)}
  + \frac{\delta^2}{L}.$$ -/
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
  have hprim := ambarzumian_quantitative_primitive_stability_1D
    hL hM hε hq hq_bd hmean hrayleigh
  set c : ℝ := (1 / L) * ∫ x in (0 : ℝ)..L, q x
  let qExt : ℝ → ℝ := fun t => q (clampIcc L t)
  have hqExt_cont : Continuous qExt := continuous_comp_clampIcc hL.le hq
  have hqExt_eq : ∀ x ∈ Icc (0 : ℝ) L, qExt x = q x := fun x hx => by
    dsimp only [qExt]; rw [clampIcc_of_mem hx]
  let F₀ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, (qExt t - c)
  have hprim' : ∫ x in (0 : ℝ)..L, (F₀ x) ^ 2 ≤ (1 + (M + ε) * L ^ 2) * (δ + ε * L) := by
    have heq : ∫ x in (0 : ℝ)..L, (F₀ x) ^ 2 =
        ∫ x in (0 : ℝ)..L, (∫ t in (0 : ℝ)..x, (q t - c)) ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hL.le] at hx
      congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hx.1] at ht
      rw [hqExt_eq t ⟨ht.1, ht.2.trans hx.2⟩]
    rw [heq]; exact hprim
  have hF₀_deriv : ∀ x : ℝ, HasDerivAt F₀ (qExt x - c) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right
      ((hqExt_cont.sub continuous_const).intervalIntegrable 0 x)
      ((hqExt_cont.sub continuous_const).stronglyMeasurableAtFilter volume (𝓝 x))
      (hqExt_cont.sub continuous_const).continuousAt
  have hF₀_cont : Continuous F₀ := continuous_iff_continuousAt.mpr fun x =>
    (hF₀_deriv x).continuousAt
  have hF₀0 : F₀ 0 = 0 := intervalIntegral.integral_same
  have hF₀L : F₀ L = 0 := by
    have heq : ∫ t in (0 : ℝ)..L, qExt t = ∫ t in (0 : ℝ)..L, q t :=
      intervalIntegral.integral_congr fun x hx =>
        hqExt_eq x (by rwa [uIcc_of_le hL.le] at hx)
    dsimp only [F₀]
    rw [intervalIntegral.integral_sub (hqExt_cont.intervalIntegrable 0 L)
        intervalIntegrable_const, heq, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    dsimp only [c]; field_simp [hL.ne']; ring
  -- Orthogonal decomposition: ∫₀^L q² = ∫₀^L (q - c)² + c² L
  have horth : ∫ x in (0 : ℝ)..L, (q x) ^ 2 =
      (∫ x in (0 : ℝ)..L, (q x - c) ^ 2) + c ^ 2 * L := by
    have hid : ∀ x ∈ uIcc (0 : ℝ) L,
        (q x) ^ 2 = ((q x - c) ^ 2 + (2 * c) * q x) - c ^ 2 := fun x _ => by ring
    have hi1 : IntervalIntegrable (fun x => (q x - c) ^ 2) volume 0 L :=
      ((hq.sub continuousOn_const).pow 2).intervalIntegrable_of_Icc hL.le
    have hi2 : IntervalIntegrable q volume 0 L := hq.intervalIntegrable_of_Icc hL.le
    rw [intervalIntegral.integral_congr hid,
      intervalIntegral.integral_sub (hi1.add (hi2.const_mul (2 * c))) intervalIntegrable_const,
      intervalIntegral.integral_add hi1 (hi2.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hmean_c : ∫ x in (0 : ℝ)..L, q x = c * L := by
      dsimp only [c]; field_simp [hL.ne']
    rw [hmean_c]; ring
  -- Exact IBP: ∫₀^L (q - c)² = -∫₀^L q' * F₀
  have hibp_q0 : ∫ x in (0 : ℝ)..L, (q x - c) ^ 2 = -(∫ x in (0 : ℝ)..L, q' x * F₀ x) := by
    have hcongr : ∫ x in (0 : ℝ)..L, (q x - c) ^ 2 =
        ∫ x in (0 : ℝ)..L, (q x - c) * (qExt x - c) :=
      intervalIntegral.integral_congr fun x hx => by
        rw [hqExt_eq x (by rwa [uIcc_of_le hL.le] at hx), sq]
    rw [hcongr]
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := L) (u := fun x => q x - c) (v := F₀) (u' := q')
      (v' := fun x => qExt x - c)
      (fun x hx => by
        rw [uIcc_of_le hL.le] at hx
        exact (hq_deriv x hx).sub_const c)
      (fun x _ => hF₀_deriv x)
      (hq'_cont.intervalIntegrable_of_Icc hL.le)
      ((hqExt_cont.sub continuous_const).intervalIntegrable 0 L)
    rw [hF₀L, hF₀0, mul_zero, mul_zero, sub_self, zero_sub] at hparts
    exact hparts
  -- Cauchy-Schwarz bound on ∫₀^L (q - c)²
  have hq0_sq_le : ∫ x in (0 : ℝ)..L, (q x - c) ^ 2 ≤
      M₁ * Real.sqrt (L * (1 + (M + ε) * L ^ 2) * (δ + ε * L)) := by
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..L, (q x - c) ^ 2 :=
      intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
    have hcs := intervalIntegral_cauchy_schwarz hL.le hq'_cont hF₀_cont.continuousOn
    have hq'_sq : ∫ x in (0 : ℝ)..L, (q' x) ^ 2 ≤ L * M₁ ^ 2 := by
      calc ∫ x in (0 : ℝ)..L, (q' x) ^ 2
          ≤ ∫ _ in (0 : ℝ)..L, M₁ ^ 2 := by
            refine intervalIntegral.integral_mono_on hL.le
              ((hq'_cont.pow 2).intervalIntegrable_of_Icc hL.le)
              intervalIntegrable_const fun x hx => ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hq'_bd x hx) 2
        _ = L * M₁ ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hF₀_sq : ∫ x in (0 : ℝ)..L, (F₀ x) ^ 2 ≤ (1 + (M + ε) * L ^ 2) * (δ + ε * L) := hprim'
    have hF₀_nn : 0 ≤ ∫ x in (0 : ℝ)..L, (F₀ x) ^ 2 :=
      intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
    have hsq_bd : (∫ x in (0 : ℝ)..L, (q x - c) ^ 2) ^ 2 ≤
        (M₁ * Real.sqrt (L * (1 + (M + ε) * L ^ 2) * (δ + ε * L))) ^ 2 := by
      have hδ_nn : 0 ≤ δ := (abs_nonneg _).trans hmean
      have hrad_nn : 0 ≤ L * (1 + (M + ε) * L ^ 2) * (δ + ε * L) := by positivity
      calc (∫ x in (0 : ℝ)..L, (q x - c) ^ 2) ^ 2
          = (∫ x in (0 : ℝ)..L, q' x * F₀ x) ^ 2 := by rw [hibp_q0, neg_sq]
        _ ≤ (∫ x in (0 : ℝ)..L, (q' x) ^ 2) * (∫ x in (0 : ℝ)..L, (F₀ x) ^ 2) := hcs
        _ ≤ (L * M₁ ^ 2) * ((1 + (M + ε) * L ^ 2) * (δ + ε * L)) :=
            mul_le_mul hq'_sq hF₀_sq hF₀_nn (by positivity)
        _ = M₁ ^ 2 * (L * (1 + (M + ε) * L ^ 2) * (δ + ε * L)) := by ring
        _ = (M₁ * Real.sqrt (L * (1 + (M + ε) * L ^ 2) * (δ + ε * L))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hrad_nn]
    nlinarith [Real.sqrt_nonneg (L * (1 + (M + ε) * L ^ 2) * (δ + ε * L)),
      mul_nonneg hM₁ (Real.sqrt_nonneg (L * (1 + (M + ε) * L ^ 2) * (δ + ε * L)))]
  have hc2L : c ^ 2 * L ≤ δ ^ 2 / L := by
    have hc_sq : (∫ x in (0 : ℝ)..L, q x) ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hmean 2
    have heq : c ^ 2 * L = (∫ x in (0 : ℝ)..L, q x) ^ 2 / L := by
      dsimp only [c]; field_simp [hL.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right hc_sq hL.le
  linarith

end Ambarzumian1D

/-! ## Section 2: Continuum 1D Sturm–Liouville Wronskian & Linearized Borg Uniqueness -/

section ContinuumSturmLiouville1D

/-- **Exact 1D Sturm–Liouville Wronskian / Borg–Alessandrini Identity:**
for any two `C²` solutions of `-u'' + q₁ u = λ u` and `-v'' + q₂ v = μ v` on `[0, L]`,
$$\int_0^L \bigl((q_1(x) - q_2(x)) - (\lambda - \mu)\bigr)\,u(x)\,v(x)\,dx
  = \bigl[u'(x)\,v(x) - u(x)\,v'(x)\bigr]_0^L.$$ -/
theorem sturm_liouville_wronskian_diff_eq_integral {L : ℝ} (hL : 0 ≤ L)
    {q₁ q₂ u u' u'' v v' v'' : ℝ → ℝ} {lam mu : ℝ}
    (hu : ∀ x ∈ Icc (0 : ℝ) L, HasDerivAt u (u' x) x)
    (hu' : ∀ x ∈ Icc (0 : ℝ) L, HasDerivAt u' (u'' x) x)
    (hv : ∀ x ∈ Icc (0 : ℝ) L, HasDerivAt v (v' x) x)
    (hv' : ∀ x ∈ Icc (0 : ℝ) L, HasDerivAt v' (v'' x) x)
    (hu_ode : ∀ x ∈ Icc (0 : ℝ) L, -u'' x + q₁ x * u x = lam * u x)
    (hv_ode : ∀ x ∈ Icc (0 : ℝ) L, -v'' x + q₂ x * v x = mu * v x)
    (hint : IntervalIntegrable
      (fun x => ((q₁ x - q₂ x) - (lam - mu)) * u x * v x) volume 0 L) :
    ∫ x in (0 : ℝ)..L, ((q₁ x - q₂ x) - (lam - mu)) * u x * v x =
      (u' L * v L - u L * v' L) - (u' 0 * v 0 - u 0 * v' 0) := by
  let W : ℝ → ℝ := fun x => u' x * v x - u x * v' x
  have hW_deriv : ∀ x ∈ uIcc (0 : ℝ) L,
      HasDerivAt W (((q₁ x - q₂ x) - (lam - mu)) * u x * v x) x := fun x hx => by
    rw [uIcc_of_le hL] at hx
    have h1 := ((hu' x hx).mul (hv x hx)).sub ((hu x hx).mul (hv' x hx))
    have h2 : u'' x * v x + u' x * v' x - (u' x * v' x + u x * v'' x) =
        ((q₁ x - q₂ x) - (lam - mu)) * u x * v x := by
      have e1 := hu_ode x hx
      have e2 := hv_ode x hx
      have hu2 : u'' x = (q₁ x - lam) * u x := by linarith
      have hv2 : v'' x = (q₂ x - mu) * v x := by linarith
      rw [hu2, hv2]; ring
    rwa [h2] at h1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hW_deriv hint

/-- **Sturm–Liouville Eigenfunction Orthogonality (`λ ≠ μ`):**
eigenfunctions of the same 1D Schrödinger operator `-y'' + q y = λ y` with distinct eigenvalues
`λ ≠ μ` and vanishing boundary Wronskian (Dirichlet, Neumann, or any separated Robin BCs) are
`L²([0, L])`-orthogonal: `∫₀^L u(x) v(x) dx = 0`. -/
theorem sturm_liouville_eigenfunction_orthogonality {L : ℝ} (hL : 0 ≤ L)
    {q u u' u'' v v' v'' : ℝ → ℝ} {lam mu : ℝ} (hne : lam ≠ mu)
    (hu : ∀ x ∈ Icc (0 : ℝ) L, HasDerivAt u (u' x) x)
    (hu' : ∀ x ∈ Icc (0 : ℝ) L, HasDerivAt u' (u'' x) x)
    (hv : ∀ x ∈ Icc (0 : ℝ) L, HasDerivAt v (v' x) x)
    (hv' : ∀ x ∈ Icc (0 : ℝ) L, HasDerivAt v' (v'' x) x)
    (hu_ode : ∀ x ∈ Icc (0 : ℝ) L, -u'' x + q x * u x = lam * u x)
    (hv_ode : ∀ x ∈ Icc (0 : ℝ) L, -v'' x + q x * v x = mu * v x)
    (hbc0 : u' 0 * v 0 - u 0 * v' 0 = 0)
    (hbcL : u' L * v L - u L * v' L = 0)
    (hint : IntervalIntegrable (fun x => u x * v x) volume 0 L) :
    ∫ x in (0 : ℝ)..L, u x * v x = 0 := by
  have hint' : IntervalIntegrable
      (fun x => ((q x - q x) - (lam - mu)) * u x * v x) volume 0 L := by
    have heq : (fun x => ((q x - q x) - (lam - mu)) * u x * v x) =
        fun x => (-(lam - mu)) * (u x * v x) := by funext x; ring
    rw [heq]; exact hint.const_mul _
  have hW := sturm_liouville_wronskian_diff_eq_integral hL hu hu' hv hv' hu_ode hv_ode hint'
  rw [hbcL, hbc0, sub_self] at hW
  have hfac : ∫ x in (0 : ℝ)..L, ((q x - q x) - (lam - mu)) * u x * v x =
      (-(lam - mu)) * ∫ x in (0 : ℝ)..L, u x * v x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [hfac] at hW
  have hne' : -(lam - mu) ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr hne)
  exact (mul_eq_zero.mp hW).resolve_left hne'

/-- **Exact Nonlinear Borg–Alessandrini Isospectral Orthogonality:**
if `-u'' + q₁ u = λ u` and `-v'' + q₂ v = λ v` share the same eigenvalue `λ` and have vanishing
boundary Wronskian at `0` and `L`, then `∫₀^L (q₁(x) - q₂(x)) u(x) v(x) dx = 0`. -/
theorem sturm_liouville_isospectral_orthogonality {L : ℝ} (hL : 0 ≤ L)
    {q₁ q₂ u u' u'' v v' v'' : ℝ → ℝ} {lam : ℝ}
    (hu : ∀ x ∈ Icc (0 : ℝ) L, HasDerivAt u (u' x) x)
    (hu' : ∀ x ∈ Icc (0 : ℝ) L, HasDerivAt u' (u'' x) x)
    (hv : ∀ x ∈ Icc (0 : ℝ) L, HasDerivAt v (v' x) x)
    (hv' : ∀ x ∈ Icc (0 : ℝ) L, HasDerivAt v' (v'' x) x)
    (hu_ode : ∀ x ∈ Icc (0 : ℝ) L, -u'' x + q₁ x * u x = lam * u x)
    (hv_ode : ∀ x ∈ Icc (0 : ℝ) L, -v'' x + q₂ x * v x = lam * v x)
    (hbc0 : u' 0 * v 0 - u 0 * v' 0 = 0)
    (hbcL : u' L * v L - u L * v' L = 0)
    (hint : IntervalIntegrable (fun x => (q₁ x - q₂ x) * u x * v x) volume 0 L) :
    ∫ x in (0 : ℝ)..L, (q₁ x - q₂ x) * u x * v x = 0 := by
  have hint' : IntervalIntegrable
      (fun x => ((q₁ x - q₂ x) - (lam - lam)) * u x * v x) volume 0 L := by
    simpa only [sub_self, sub_zero] using hint
  have hW := sturm_liouville_wronskian_diff_eq_integral hL hu hu' hv hv' hu_ode hv_ode hint'
  simpa only [sub_self, sub_zero, hbcL, hbc0] using hW

/-- **Linearized Two-Spectrum Borg Uniqueness on `[0, π]`:**
if `q : ℝ → ℝ` is continuous on `[0, π]` and orthogonal to all cosine modes
`∫₀^π q(x) cos(n x) dx = 0` for all `n : ℕ`, then `q x = 0` for all `x ∈ [0, π]`.

Proved from first principles via product-to-sum induction `(cos x)^m ∈ span {cos(k x)}` +
Weierstrass polynomial approximation on `[-1, 1]` composed with `arccos`. -/
theorem borg_cosine_moment_uniqueness_1D {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 Real.pi))
    (hmom : ∀ n : ℕ, ∫ x in (0 : ℝ)..Real.pi, q x * Real.cos ((n : ℝ) * x) = 0) :
    ∀ x ∈ Icc (0 : ℝ) Real.pi, q x = 0 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  -- Step 1: ∫₀^π q(x) * (cos x)^m * cos(n x) = 0 for all m, n : ℕ by product-to-sum induction!
  have hpow_cos : ∀ m n : ℕ,
      ∫ x in (0 : ℝ)..Real.pi, q x * (Real.cos x) ^ m * Real.cos ((n : ℝ) * x) = 0 := by
    intro m
    induction m with
    | zero =>
      intro n
      simpa only [pow_zero, mul_one] using hmom n
    | succ m ih =>
      intro n
      match n with
      | 0 =>
        have heq : (fun x => q x * (Real.cos x) ^ (m + 1) * Real.cos ((0 : ℕ) * x)) =
            fun x => q x * (Real.cos x) ^ m * Real.cos (((1 : ℕ) : ℝ) * x) := by
          funext x; simp [pow_succ]; ring
        rw [heq]; exact ih 1
      | n + 1 =>
        have heq : (fun x => q x * (Real.cos x) ^ (m + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x)) =
            fun x => (1 / 2 : ℝ) *
              (q x * (Real.cos x) ^ m * Real.cos (((n + 2 : ℕ) : ℝ) * x) +
               q x * (Real.cos x) ^ m * Real.cos ((n : ℝ) * x)) := by
          funext x
          have h1 : (((n + 2 : ℕ) : ℝ) * x) = (((n + 1 : ℕ) : ℝ) * x) + x := by push_cast; ring
          have h2 : ((n : ℝ) * x) = (((n + 1 : ℕ) : ℝ) * x) - x := by push_cast; ring
          rw [h1, h2, Real.cos_add, Real.cos_sub, pow_succ]
          ring
        have hi1 : IntervalIntegrable
            (fun x => q x * (Real.cos x) ^ m * Real.cos (((n + 2 : ℕ) : ℝ) * x))
            volume 0 Real.pi :=
          ((hq.mul (Real.continuous_cos.pow m).continuousOn).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
            |>.intervalIntegrable_of_Icc hpi.le
        have hi2 : IntervalIntegrable
            (fun x => q x * (Real.cos x) ^ m * Real.cos ((n : ℝ) * x))
            volume 0 Real.pi :=
          ((hq.mul (Real.continuous_cos.pow m).continuousOn).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
            |>.intervalIntegrable_of_Icc hpi.le
        rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
          ih (n + 2), ih n, add_zero, mul_zero]
  have hpow : ∀ m : ℕ, ∫ x in (0 : ℝ)..Real.pi, q x * (Real.cos x) ^ m = 0 := fun m => by
    simpa only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] using hpow_cos m 0
  -- Step 2: ∫₀^π q(x) * p.eval (cos x) = 0 for EVERY polynomial p : ℝ[X]
  have hpoly : ∀ p : ℝ[X], ∫ x in (0 : ℝ)..Real.pi, q x * p.eval (Real.cos x) = 0 := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      have heq : (fun x => q x * (C a).eval (Real.cos x)) =
          fun x => a * (q x * (Real.cos x) ^ 0) := by
        funext x; simp [mul_comm]
      rw [heq, intervalIntegral.integral_const_mul, hpow 0, mul_zero]
    | add p₁ p₂ ih₁ ih₂ =>
      have heq : (fun x => q x * (p₁ + p₂).eval (Real.cos x)) =
          fun x => q x * p₁.eval (Real.cos x) + q x * p₂.eval (Real.cos x) := by
        funext x; simp [mul_add]
      have hi1 : IntervalIntegrable (fun x => q x * p₁.eval (Real.cos x)) volume 0 Real.pi :=
        (hq.mul (p₁.continuous.comp Real.continuous_cos).continuousOn).intervalIntegrable_of_Icc
          hpi.le
      have hi2 : IntervalIntegrable (fun x => q x * p₂.eval (Real.cos x)) volume 0 Real.pi :=
        (hq.mul (p₂.continuous.comp Real.continuous_cos).continuousOn).intervalIntegrable_of_Icc
          hpi.le
      rw [heq, intervalIntegral.integral_add hi1 hi2, ih₁, ih₂, add_zero]
    | monomial n a _ =>
      have heq : (fun x => q x * (C a * X ^ (n + 1)).eval (Real.cos x)) =
          fun x => a * (q x * (Real.cos x) ^ (n + 1)) := by
        funext x; simp [eval_mul, eval_C, eval_pow, eval_X]; ring
      rw [heq, intervalIntegral.integral_const_mul, hpow (n + 1), mul_zero]
  -- Step 3: Weierstrass approximation of f(y) = q(arccos y) on [-1, 1] forces ∫₀^π q² = 0!
  let f : ℝ → ℝ := fun y => q (Real.arccos y)
  have hf_cont : ContinuousOn f (Icc (-1 : ℝ) 1) := by
    refine hq.comp Real.continuous_arccos.continuousOn fun y hy => ?_
    exact ⟨Real.arccos_nonneg y, Real.arccos_le_pi y⟩
  have hq2_zero : ∫ x in (0 : ℝ)..Real.pi, (q x) ^ 2 = 0 := by
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..Real.pi, (q x) ^ 2 :=
      intervalIntegral.integral_nonneg hpi.le (fun _ _ => sq_nonneg _)
    by_contra hne
    have hpos : 0 < ∫ x in (0 : ℝ)..Real.pi, (q x) ^ 2 := lt_of_le_of_ne hnn (Ne.symm hne)
    set L1 : ℝ := ∫ x in (0 : ℝ)..Real.pi, |q x|
    have hL1_nn : 0 ≤ L1 := intervalIntegral.integral_nonneg hpi.le (fun _ _ => abs_nonneg _)
    set ε : ℝ := (∫ x in (0 : ℝ)..Real.pi, (q x) ^ 2) / (2 * (L1 + 1))
    have hε_pos : 0 < ε := div_pos hpos (by positivity)
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf_cont ε hε_pos
    have hbound : ∫ x in (0 : ℝ)..Real.pi, (q x) ^ 2 ≤ ε * L1 := by
      have hsub : ∫ x in (0 : ℝ)..Real.pi, (q x) ^ 2 =
          ∫ x in (0 : ℝ)..Real.pi, q x * (q x - p.eval (Real.cos x)) := by
        have h1 : ∀ x, q x * (q x - p.eval (Real.cos x)) =
            (q x) ^ 2 - q x * p.eval (Real.cos x) := fun x => by ring
        simp_rw [h1]
        have hi1 : IntervalIntegrable (fun x => (q x) ^ 2) volume 0 Real.pi :=
          (hq.pow 2).intervalIntegrable_of_Icc hpi.le
        have hi2 : IntervalIntegrable (fun x => q x * p.eval (Real.cos x)) volume 0 Real.pi :=
          (hq.mul (p.continuous.comp Real.continuous_cos).continuousOn).intervalIntegrable_of_Icc
            hpi.le
        rw [intervalIntegral.integral_sub hi1 hi2, hpoly p, sub_zero]
      rw [hsub]
      calc ∫ x in (0 : ℝ)..Real.pi, q x * (q x - p.eval (Real.cos x))
          ≤ ∫ x in (0 : ℝ)..Real.pi, |q x * (q x - p.eval (Real.cos x))| :=
            intervalIntegral.integral_mono_on hpi.le
              ((hq.mul (hq.sub (p.continuous.comp Real.continuous_cos).continuousOn))
                |>.intervalIntegrable_of_Icc hpi.le)
              ((hq.mul (hq.sub (p.continuous.comp Real.continuous_cos).continuousOn)).abs
                |>.intervalIntegrable_of_Icc hpi.le)
              (fun x _ => le_abs_self _)
        _ ≤ ∫ x in (0 : ℝ)..Real.pi, ε * |q x| := by
            refine intervalIntegral.integral_mono_on hpi.le
              ((hq.mul (hq.sub (p.continuous.comp Real.continuous_cos).continuousOn)).abs
                |>.intervalIntegrable_of_Icc hpi.le)
              ((continuousOn_const.mul hq.abs).intervalIntegrable_of_Icc hpi.le)
              fun x hx => ?_
            rw [abs_mul, mul_comm ε]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hcos_mem : Real.cos x ∈ Icc (-1 : ℝ) 1 :=
              ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩
            have hnear := hp (Real.cos x) hcos_mem
            dsimp only [f] at hnear
            rw [Real.arccos_cos hx.1 hx.2] at hnear
            rw [abs_sub_comm]
            exact hnear.le
        _ = ε * L1 := intervalIntegral.integral_const_mul ε _
    have hstrict : ε * L1 < ∫ x in (0 : ℝ)..Real.pi, (q x) ^ 2 := by
      dsimp only [ε]
      have hden : 0 < 2 * (L1 + 1) := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith
    linarith
  intro x hx
  have hsq := intervalIntegral_eq_zero_imp_eq_zero_on_Icc hpi
    (hq.pow 2) (fun _ _ => sq_nonneg _) hq2_zero x hx
  exact sq_eq_zero_iff.mp hsq

/-- **Linearized Single-Spectrum Symmetric Borg Uniqueness on `[0, π]`:**
if `q : ℝ → ℝ` is continuous on `[0, π]`, symmetric (`∀ x ∈ [0, π], q (π - x) = q x`), has
mean zero (`∫₀^π q = 0`), and satisfies the first-order Dirichlet isospectral condition
`∫₀^π q(x) sin²(n x) dx = 0` for all `n ≥ 1`, then `q x = 0` for all `x ∈ [0, π]`. -/
theorem borg_symmetric_single_spectrum_linearized_uniqueness_1D {q : ℝ → ℝ}
    (hq : ContinuousOn q (Icc 0 Real.pi))
    (hsym : ∀ x ∈ Icc (0 : ℝ) Real.pi, q (Real.pi - x) = q x)
    (hmean : ∫ x in (0 : ℝ)..Real.pi, q x = 0)
    (hsin2 : ∀ n : ℕ, 1 ≤ n →
      ∫ x in (0 : ℝ)..Real.pi, q x * (Real.sin ((n : ℝ) * x)) ^ 2 = 0) :
    ∀ x ∈ Icc (0 : ℝ) Real.pi, q x = 0 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  -- Step 1: ∫₀^π q(x) cos(2 n x) dx = 0 for all n : ℕ
  have hcos2 : ∀ n : ℕ, ∫ x in (0 : ℝ)..Real.pi, q x * Real.cos (2 * (n : ℝ) * x) = 0 := fun n => by
    by_cases hn : n = 0
    · subst hn; simpa only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one] using hmean
    · have h1 : ∀ x, q x * Real.cos (2 * (n : ℝ) * x) =
          q x - 2 * (q x * (Real.sin ((n : ℝ) * x)) ^ 2) := fun x => by
        have hcos : Real.cos (2 * (n : ℝ) * x) = 1 - 2 * (Real.sin ((n : ℝ) * x)) ^ 2 := by
          rw [show 2 * (n : ℝ) * x = 2 * ((n : ℝ) * x) by ring, Real.cos_two_mul]
          linarith [Real.sin_sq_add_cos_sq ((n : ℝ) * x)]
        rw [hcos]; ring
      simp_rw [h1]
      have hi1 : IntervalIntegrable q volume 0 Real.pi := hq.intervalIntegrable_of_Icc hpi.le
      have hi2 : IntervalIntegrable (fun x => 2 * (q x * (Real.sin ((n : ℝ) * x)) ^ 2))
          volume 0 Real.pi :=
        (continuousOn_const.mul (hq.mul
          ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).continuousOn))
          |>.intervalIntegrable_of_Icc hpi.le
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
        hmean, hsin2 n (Nat.pos_of_ne_zero hn), mul_zero, sub_zero]
  -- Step 2: By symmetry q(π - x) = q(x), ∫₀^π q(x) cos(2 n x) = 2 ∫₀^{π/2} q(x) cos(2 n x)
  have hhalf : ∀ n : ℕ,
      ∫ x in (0 : ℝ)..(Real.pi / 2), q x * Real.cos (2 * (n : ℝ) * x) = 0 := fun n => by
    have hcont : ContinuousOn (fun x => q x * Real.cos (2 * (n : ℝ) * x)) (Icc 0 Real.pi) :=
      hq.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
    have hi_left : IntervalIntegrable (fun x => q x * Real.cos (2 * (n : ℝ) * x))
        volume 0 (Real.pi / 2) :=
      (hcont.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith)
    have hi_right : IntervalIntegrable (fun x => q x * Real.cos (2 * (n : ℝ) * x))
        volume (Real.pi / 2) Real.pi :=
      (hcont.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by linarith)
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals hi_left hi_right).symm
    have hsub1 : ∫ x in (Real.pi / 2)..Real.pi, q x * Real.cos (2 * (n : ℝ) * x) =
        ∫ x in (0 : ℝ)..(Real.pi / 2), q x * Real.cos (2 * (n : ℝ) * x) := by
      have hrefl := intervalIntegral.integral_comp_sub_left
        (f := fun x => q x * Real.cos (2 * (n : ℝ) * x)) Real.pi (a := (0 : ℝ)) (b := Real.pi / 2)
      have hsub_eq : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
      rw [sub_zero, hsub_eq] at hrefl
      rw [← hrefl]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (by linarith)] at hx
      have hx_pi : x ∈ Icc (0 : ℝ) Real.pi := ⟨hx.1, hx.2.trans (by linarith)⟩
      rw [hsym x hx_pi]
      congr 1
      have harg : 2 * (n : ℝ) * (Real.pi - x) = (-(2 * (n : ℝ) * x)) + (n : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
    have hsum0 : (∫ x in (0 : ℝ)..(Real.pi / 2), q x * Real.cos (2 * (n : ℝ) * x)) +
        (∫ x in (Real.pi / 2)..Real.pi, q x * Real.cos (2 * (n : ℝ) * x)) = 0 := by
      rw [← hsplit, hcos2 n]
    linarith
  -- Step 3: Rescale y = 2 x to [0, π] and apply borg_cosine_moment_uniqueness_1D!
  let r : ℝ → ℝ := fun y => q (y / 2)
  have hr_cont : ContinuousOn r (Icc 0 Real.pi) := by
    refine hq.comp (continuous_id.div_const 2).continuousOn fun y hy => ?_
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hr_mom : ∀ n : ℕ, ∫ y in (0 : ℝ)..Real.pi, r y * Real.cos ((n : ℝ) * y) = 0 := fun n => by
    have hchg := intervalIntegral.integral_comp_mul_left
      (f := fun y => r y * Real.cos ((n : ℝ) * y)) (a := (0 : ℝ)) (b := Real.pi / 2)
      (by norm_num : (2 : ℝ) ≠ 0)
    have hmul0 : (2 : ℝ) * 0 = 0 := by ring
    have hmulpi : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
    rw [hmul0, hmulpi] at hchg
    have hcongr : ∫ x in (0 : ℝ)..(Real.pi / 2), r (2 * x) * Real.cos ((n : ℝ) * (2 * x)) =
        ∫ x in (0 : ℝ)..(Real.pi / 2), q x * Real.cos (2 * (n : ℝ) * x) :=
      intervalIntegral.integral_congr fun x _ => by
        dsimp only [r]
        rw [show (2 * x) / 2 = x by ring, show (n : ℝ) * (2 * x) = 2 * (n : ℝ) * x by ring]
    rw [hcongr, hhalf n] at hchg
    have hne : (2 : ℝ)⁻¹ ≠ 0 := by norm_num
    exact (smul_eq_zero.mp hchg.symm).resolve_left hne
  have hr_zero := borg_cosine_moment_uniqueness_1D hr_cont hr_mom
  intro x hx
  rcases le_total x (Real.pi / 2) with hle | hge
  · have h2x : 2 * x ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith [hx.1], by linarith⟩
    have h := hr_zero (2 * x) h2x
    dsimp only [r] at h
    rwa [show 2 * x / 2 = x by ring] at h
  · rw [← hsym x hx]
    have h2x : 2 * (Real.pi - x) ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith [hx.2], by linarith⟩
    have h := hr_zero (2 * (Real.pi - x)) h2x
    dsimp only [r] at h
    rwa [show 2 * (Real.pi - x) / 2 = Real.pi - x by ring] at h

end ContinuumSturmLiouville1D

/-! ## Section 3: Exact Nonlinear Discrete 1D Schrödinger / Jacobi Inverse Spectral Uniqueness -/

section DiscreteInverseSpectral1D

/-- The `n × n` real symmetric tridiagonal discrete 1D Schrödinger / Jacobi operator
`(H_q ψ)_i = ψ_{i-1} + q_i ψ_i + ψ_{i+1}` with diagonal potential `q : ℕ → ℝ` and
unit off-diagonal couplings `1`. -/
def schrodMatrix (q : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j then q i.val
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
    else 0

/-- The discrete Schrödinger matrix `schrodMatrix q n` is symmetric. -/
theorem schrodMatrix_isSymm (q : ℕ → ℝ) (n : ℕ) : (schrodMatrix q n).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, schrodMatrix, Matrix.of_apply]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, or_comm]

/-- Left-shifted potential `shiftPot q m j = q (m + j)`. -/
def shiftPot (q : ℕ → ℝ) (m : ℕ) : ℕ → ℝ := fun j => q (m + j)

/-- Reversed potential `revPot q n j = q (n - 1 - j)` for `j < n` (and `0` otherwise). -/
def revPot (q : ℕ → ℝ) (n : ℕ) : ℕ → ℝ := fun j => if j < n then q (n - 1 - j) else 0

/-- Orthogonal characteristic polynomial sequence `P_k(λ) = det(λ I_k - H_q)` of the discrete 1D
Schrödinger operator: `P_0 = 1`, `P_1 = X - q_0`, `P_{k+2} = (X - q_{k+1}) P_{k+1} - P_k`. -/
noncomputable def schrodPoly (q : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X - C (q 0)
  | k + 2 => (X - C (q (k + 1))) * schrodPoly q (k + 1) - schrodPoly q k

private lemma schrodPoly_congr {q q' : ℕ → ℝ} {k : ℕ} (h : ∀ j < k, q j = q' j) :
    schrodPoly q k = schrodPoly q' k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 =>
      simp only [schrodPoly]
      rw [h 0 (by omega)]
    | k + 2 =>
      simp only [schrodPoly]
      rw [h (k + 1) (by omega),
        ih (k + 1) (by omega) (fun j hj => h j (by omega)),
        ih k (by omega) (fun j hj => h j (by omega))]

/-- **Monicity and Exact Degree of `schrodPoly`:**
for every `k : ℕ`, `schrodPoly q k` is monic of exact degree `k`. -/
theorem schrodPoly_monic_and_natDegree (q : ℕ → ℝ) (k : ℕ) :
    (schrodPoly q k).Monic ∧ (schrodPoly q k).natDegree = k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [schrodPoly]
    | 1 => exact ⟨monic_X_sub_C (q 0), natDegree_X_sub_C (q 0)⟩
    | k + 2 =>
      obtain ⟨hm1, hd1⟩ := ih (k + 1) (by omega)
      obtain ⟨hm0, hd0⟩ := ih k (by omega)
      have hprod_mon : ((X - C (q (k + 1))) * schrodPoly q (k + 1)).Monic :=
        (monic_X_sub_C _).mul hm1
      have hprod_deg : ((X - C (q (k + 1))) * schrodPoly q (k + 1)).natDegree = k + 2 := by
        rw [(monic_X_sub_C (q (k + 1))).natDegree_mul hm1, natDegree_X_sub_C, hd1]
        omega
      have hlt : (schrodPoly q k).degree <
          ((X - C (q (k + 1))) * schrodPoly q (k + 1)).degree := by
        rw [degree_eq_natDegree hm0.ne_zero, degree_eq_natDegree hprod_mon.ne_zero, hd0, hprod_deg]
        exact_mod_cast (by omega : k < k + 2)
      simp only [schrodPoly]
      refine ⟨hprod_mon.sub_of_left hlt, ?_⟩
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hd0, hprod_deg]; omega), hprod_deg]

/-- **Consecutive Coprimality (`gcd(P_{k+1}, P_k) = 1`):**
consecutive characteristic polynomials of any discrete 1D Schrödinger operator are coprime. -/
theorem schrodPoly_isCoprime (q : ℕ → ℝ) (k : ℕ) :
    IsCoprime (schrodPoly q (k + 1)) (schrodPoly q k) := by
  induction k with
  | zero =>
    simp only [schrodPoly]
    exact isCoprime_one_right
  | succ k ih =>
    obtain ⟨u, v, huv⟩ := ih
    refine ⟨-v, u + v * (X - C (q (k + 1))), ?_⟩
    simp only [schrodPoly]
    linear_combination huv

/-- **Exact Transfer-Matrix Splitting Identity:**
for every `m ≥ 1` and `r ≥ 1`,
$$P_{m+r}(q) = P_m(q)\,P_r(\mathrm{shift}_m q) - P_{m-1}(q)\,P_{r-1}(\mathrm{shift}_{m+1} q).$$ -/
theorem schrodPoly_split_identity (q : ℕ → ℝ) {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    schrodPoly q (m + r) =
      schrodPoly q m * schrodPoly (shiftPot q m) r -
      schrodPoly q (m - 1) * schrodPoly (shiftPot q (m + 1)) (r - 1) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  -- m = m' + 1; induct on r ≥ 1 using strong induction
  induction r using Nat.strongRecOn with
  | ind r ih =>
    match r with
    | 0 => omega
    | 1 =>
      simp only [Nat.add_sub_cancel, Nat.sub_self, schrodPoly, mul_one, shiftPot, add_zero]
      ring
    | 2 =>
      simp only [Nat.add_sub_cancel, show 2 - 1 = 1 by rfl, schrodPoly, shiftPot]
      rw [show m' + 1 + (0 + 1) = m' + 1 + 1 by omega, show m' + 1 + 0 = m' + 1 by omega,
        show m' + 1 + 1 + 0 = m' + 1 + 1 by omega]
      ring
    | r + 3 =>
      have ih1 := ih (r + 2) (by omega) (by omega)
      have ih0 := ih (r + 1) (by omega) (by omega)
      have hstep : schrodPoly q (m' + 1 + (r + 3)) =
          (X - C (q (m' + 1 + (r + 2)))) * schrodPoly q (m' + 1 + (r + 2)) -
            schrodPoly q (m' + 1 + (r + 1)) := by
        rw [show m' + 1 + (r + 3) = (m' + r + 2) + 2 by omega,
          show m' + 1 + (r + 2) = (m' + r + 2) + 1 by omega,
          show m' + 1 + (r + 1) = m' + r + 2 by omega]
        rfl
      rw [hstep, ih1, ih0]
      have hR : schrodPoly (shiftPot q (m' + 1)) (r + 3) =
          (X - C (q (m' + 1 + (r + 2)))) * schrodPoly (shiftPot q (m' + 1)) (r + 2) -
            schrodPoly (shiftPot q (m' + 1)) (r + 1) := by
        simp only [schrodPoly, shiftPot]
      have hS : schrodPoly (shiftPot q (m' + 1 + 1)) (r + 3 - 1) =
          (X - C (q (m' + 1 + (r + 2)))) * schrodPoly (shiftPot q (m' + 1 + 1)) (r + 2 - 1) -
            schrodPoly (shiftPot q (m' + 1 + 1)) (r + 1 - 1) := by
        rw [show r + 3 - 1 = r + 2 by omega, show r + 2 - 1 = r + 1 by omega,
          show r + 1 - 1 = r by omega]
        simp only [schrodPoly, shiftPot]
        rw [show m' + 1 + 1 + (r + 1) = m' + 1 + (r + 2) by omega]
      rw [hR, hS]
      ring

/-- Exact left-expansion recurrence:
`P_{k+2}(q) = (X - C (q 0)) * P_{k+1}(shiftPot q 1) - P_k(shiftPot q 2)`. -/
private lemma schrodPoly_left_recurrence (q : ℕ → ℝ) (k : ℕ) :
    schrodPoly q (k + 2) =
      (X - C (q 0)) * schrodPoly (shiftPot q 1) (k + 1) -
        schrodPoly (shiftPot q 2) k := by
  have h := schrodPoly_split_identity q (m := 1) (r := k + 1) le_rfl (by omega)
  rw [show 1 + (k + 1) = k + 2 by omega, show 1 - 1 = 0 by rfl,
    show k + 1 - 1 = k by omega, show (1 : ℕ) + 1 = 2 by rfl] at h
  simpa only [schrodPoly, one_mul] using h

/-- **Exact Matrix-Determinant Bridge:**
the characteristic polynomial `(schrodMatrix q n).charpoly = det(X·I - H_q)` of the `n × n`
tridiagonal discrete Schrödinger matrix equals `schrodPoly q n` for every `n : ℕ`. -/
theorem schrodMatrix_charpoly_eq_schrodPoly (q : ℕ → ℝ) (n : ℕ) :
    (schrodMatrix q n).charpoly = schrodPoly q n := by
  induction n using Nat.strongRecOn generalizing q with
  | ind n ih =>
    match n with
    | 0 => simp [Matrix.charpoly_isEmpty, schrodPoly]
    | 1 =>
      simp only [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq,
        schrodMatrix, Matrix.of_apply, Fin.val_zero, ↓reduceIte, schrodPoly]
    | k + 2 =>
      rw [schrodPoly_left_recurrence q k, ← ih (k + 1) (by omega) (shiftPot q 1),
        ← ih k (by omega) (shiftPot q 2)]
      simp only [Matrix.charpoly]
      set M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ[X] := (schrodMatrix q (k + 2)).charmatrix
      rw [Matrix.det_succ_row_zero M]
      -- Only j = 0 and j = 1 contribute in row 0 of M!
      have hM00 : M 0 0 = X - C (q 0) := by
        simp [M, Matrix.charmatrix_apply_eq, schrodMatrix]
      have hM01 : M 0 (Fin.succ 0) = -1 := by
        simp [M, schrodMatrix]
      have hM0_gt : ∀ j : Fin (k + 2), j ≠ 0 → j ≠ Fin.succ 0 → M 0 j = 0 := fun j hj0 hj1 => by
        have hne : (0 : Fin (k + 2)) ≠ j := Ne.symm hj0
        have hjv1 : (1 : ℕ) ≠ j.val := fun h => hj1 (Fin.ext h.symm)
        simp [M, schrodMatrix, hne, hjv1]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have htail0 : ∑ j : Fin k,
          (-1 : ℝ[X]) ^ (j.succ.succ : ℕ) * M 0 j.succ.succ *
            (M.submatrix Fin.succ j.succ.succ.succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have h1 : j.succ.succ ≠ 0 := Fin.succ_ne_zero _
        have h2 : j.succ.succ ≠ Fin.succ 0 := fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)
        rw [hM0_gt _ h1 h2, mul_zero, zero_mul]
      rw [htail0, add_zero]
      -- Submatrix for j = 0 is exactly charmatrix (schrodMatrix (shiftPot q 1) (k + 1))!
      have hsub0 : M.submatrix Fin.succ (0 : Fin (k + 2)).succAbove =
          (schrodMatrix (shiftPot q 1) (k + 1)).charmatrix := by
        ext i j
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, M]
        by_cases hij : i = j
        · subst hij
          simp [Matrix.charmatrix_apply_eq, schrodMatrix, shiftPot, add_comm]
        · have hsij : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
          simp only [Matrix.charmatrix_apply_ne _ _ _ hsij, Matrix.charmatrix_apply_ne _ _ _ hij,
            schrodMatrix, Matrix.of_apply, hsij, hij, ↓reduceIte, Fin.val_succ]
          have hiff : (i.val + 1 + 1 = j.val + 1 ∨ j.val + 1 + 1 = i.val + 1) ↔
              (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
          simp only [hiff]
      -- Submatrix for j = 1: expand along column 0!
      set N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ[X] :=
        M.submatrix Fin.succ (Fin.succ (0 : Fin (k + 1))).succAbove
      have hN_det : N.det = -(schrodMatrix (shiftPot q 2) k).charmatrix.det := by
        rw [Matrix.det_succ_column_zero N]
        rw [Fin.sum_univ_succ]
        have hN00 : N 0 0 = -1 := by
          have hsa : (Fin.succ (0 : Fin (k + 1))).succAbove 0 = 0 := by simp
          simp only [N, Matrix.submatrix_apply, hsa, M]
          simp [schrodMatrix]
        have hN_gt : ∀ i : Fin k, N i.succ 0 = 0 := fun i => by
          have hsa : (Fin.succ (0 : Fin (k + 1))).succAbove 0 = 0 := by simp
          have hne : i.succ.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero _
          simp only [N, Matrix.submatrix_apply, hsa, M]
          simp [schrodMatrix, hne]
        have htailN : ∑ i : Fin k,
            (-1 : ℝ[X]) ^ (i.succ : ℕ) * N i.succ 0 *
              (N.submatrix i.succ.succAbove Fin.succ).det = 0 := by
          refine Finset.sum_eq_zero fun i _ => by rw [hN_gt i, mul_zero, zero_mul]
        rw [htailN, add_zero]
        have hsub1 : N.submatrix (0 : Fin (k + 1)).succAbove Fin.succ =
            (schrodMatrix (shiftPot q 2) k).charmatrix := by
          ext i j
          have hsa : (Fin.succ (0 : Fin (k + 1))).succAbove j.succ = j.succ.succ := by
            apply Fin.ext; simp [Fin.succAbove]
          simp only [N, Matrix.submatrix_apply, Fin.succAbove_zero, hsa, M]
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.charmatrix_apply_eq, schrodMatrix, Matrix.of_apply, ↓reduceIte,
              shiftPot, Fin.val_succ]
            rw [show i.val + 1 + 1 = 2 + i.val by omega]
          · have hsij : i.succ.succ ≠ j.succ.succ :=
              fun h => hij (Fin.succ_injective _ (Fin.succ_injective _ h))
            simp only [Matrix.charmatrix_apply_ne _ _ _ hsij, Matrix.charmatrix_apply_ne _ _ _ hij,
              schrodMatrix, Matrix.of_apply, hsij, hij, ↓reduceIte, Fin.val_succ]
            have hiff : (i.val + 1 + 1 + 1 = j.val + 1 + 1 ∨ j.val + 1 + 1 + 1 = i.val + 1 + 1) ↔
                (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
            simp only [hiff]
        rw [hN00, hsub1]
        simp
      rw [hM00, hM01, hsub0, hN_det]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
      ring

/-- Reversing the potential leaves `schrodPoly q n` invariant (via anti-diagonal similarity of
`schrodMatrix`). -/
private lemma schrodPoly_revPot_eq (q : ℕ → ℝ) (n : ℕ) :
    schrodPoly (revPot q n) n = schrodPoly q n := by
  rw [← schrodMatrix_charpoly_eq_schrodPoly, ← schrodMatrix_charpoly_eq_schrodPoly]
  simp only [Matrix.charpoly]
  have hsub : (schrodMatrix (revPot q n) n).charmatrix =
      (schrodMatrix q n).charmatrix.submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.revPerm_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.charmatrix_apply_eq, schrodMatrix, Matrix.of_apply, ↓reduceIte,
        revPot, i.2, Fin.val_rev]
      rw [show n - 1 - i.val = n - (i.val + 1) by omega]
    · have hrev : i.rev ≠ j.rev := fun h => hij (Fin.rev_injective h)
      simp only [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.charmatrix_apply_ne _ _ _ hrev,
        schrodMatrix, Matrix.of_apply, hij, hrev, ↓reduceIte, Fin.val_rev]
      have hi := i.2
      have hj := j.2
      have hiff : (i.val + 1 = j.val ∨ j.val + 1 = i.val) ↔
          (n - (i.val + 1) + 1 = n - (j.val + 1) ∨ n - (j.val + 1) + 1 = n - (i.val + 1)) := by
        omega
      simp only [hiff]
  rw [hsub, Matrix.det_submatrix_equiv_self]

/-- **Exact Discrete Christoffel–Darboux / Wronskian Determinant Identity:**
for every `n ≥ 2`,
$$P_n(q)\,P_{n-2}(\mathrm{shift}_1 q) - P_{n-1}(q)\,P_{n-1}(\mathrm{shift}_1 q) = -1.$$ -/
theorem schrodPoly_christoffel_darboux_det (q : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    schrodPoly q n * schrodPoly (shiftPot q 1) (n - 2) -
      schrodPoly q (n - 1) * schrodPoly (shiftPot q 1) (n - 1) = -1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- n = k + 2; induct on k
  induction k with
  | zero =>
    simp only [show 2 - 2 = 0 by rfl, show 2 - 1 = 1 by rfl,
      schrodPoly, shiftPot, mul_one, zero_add]
    ring
  | succ k ih =>
    have hP : schrodPoly q (k + 1 + 2) =
        (X - C (q (k + 2))) * schrodPoly q (k + 2) - schrodPoly q (k + 1) := by
      rw [show k + 1 + 2 = (k + 1) + 2 from rfl]
      simp only [schrodPoly]
    have hS : schrodPoly (shiftPot q 1) (k + 1 + 2 - 1) =
        (X - C (q (k + 2))) * schrodPoly (shiftPot q 1) (k + 1) -
          schrodPoly (shiftPot q 1) k := by
      rw [show k + 1 + 2 - 1 = k + 2 by omega]
      simp only [schrodPoly, shiftPot]
      rw [show 1 + (k + 1) = k + 2 by omega]
    rw [show k + 1 + 2 - 2 = k + 1 by omega, show k + 1 + 2 - 1 = k + 2 by omega]
    rw [hP, show schrodPoly (shiftPot q 1) (k + 2) =
        (X - C (q (k + 2))) * schrodPoly (shiftPot q 1) (k + 1) -
          schrodPoly (shiftPot q 1) k from by
      simpa only [show k + 1 + 2 - 1 = k + 2 by omega] using hS]
    have ih' := ih (by omega)
    rw [show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega] at ih'
    linear_combination ih'

/-- Constructive one-step recovery of `(a, R)` from `(X - C a) * P - R` when `P` is monic of
degree `k` and `deg R < k`. -/
private lemma monic_step_unique {P R R' : ℝ[X]} {a a' : ℝ} {k : ℕ}
    (hP_mon : P.Monic) (hP_deg : P.natDegree = k)
    (hR_lt : R.degree < (k : WithBot ℕ)) (hR'_lt : R'.degree < (k : WithBot ℕ))
    (heq : (X - C a) * P - R = (X - C a') * P - R') :
    a = a' ∧ R = R' := by
  have hdiff : C (a' - a) * P = R - R' := by
    rw [map_sub]
    linear_combination heq
  have ha : a = a' := by
    by_contra hne
    have hne' : a' - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hdeg_lhs : (C (a' - a) * P).degree = (k : WithBot ℕ) := by
      rw [degree_C_mul hne', degree_eq_natDegree hP_mon.ne_zero, hP_deg]
    have hdeg_rhs : (R - R').degree < (k : WithBot ℕ) :=
      lt_of_le_of_lt (degree_sub_le R R') (max_lt hR_lt hR'_lt)
    rw [hdiff] at hdeg_lhs
    exact lt_irrefl _ (hdeg_lhs ▸ hdeg_rhs)
  subst ha
  refine ⟨rfl, ?_⟩
  linear_combination -heq

/-- Right-to-left peeling: `(schrodPoly q (k + 1), schrodPoly q k)` uniquely determines all
entries `q 0, ..., q k`. -/
private lemma schrodPoly_pair_unique {q q' : ℕ → ℝ} :
    ∀ k : ℕ, schrodPoly q (k + 1) = schrodPoly q' (k + 1) →
      schrodPoly q k = schrodPoly q' k →
      ∀ j < k + 1, q j = q' j := by
  intro k
  induction k with
  | zero =>
    intro h1 _ j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [schrodPoly] at h1
    have hc := congrArg (fun p : ℝ[X] => p.eval 0) h1
    simpa only [eval_sub, eval_X, eval_C, zero_sub, neg_inj] using hc
  | succ k ih =>
    intro h2 h1
    obtain ⟨hm, hd⟩ := schrodPoly_monic_and_natDegree q (k + 1)
    obtain ⟨hm0, hd0⟩ := schrodPoly_monic_and_natDegree q k
    obtain ⟨hm0', hd0'⟩ := schrodPoly_monic_and_natDegree q' k
    have hR : (schrodPoly q k).degree < ((k + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree hm0.ne_zero, hd0]; exact_mod_cast (by omega : k < k + 1)
    have hR' : (schrodPoly q' k).degree < ((k + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree hm0'.ne_zero, hd0']; exact_mod_cast (by omega : k < k + 1)
    have heq : (X - C (q (k + 1))) * schrodPoly q (k + 1) - schrodPoly q k =
        (X - C (q' (k + 1))) * schrodPoly q (k + 1) - schrodPoly q' k := by
      calc (X - C (q (k + 1))) * schrodPoly q (k + 1) - schrodPoly q k
          = schrodPoly q (k + 2) := rfl
        _ = schrodPoly q' (k + 2) := h2
        _ = (X - C (q' (k + 1))) * schrodPoly q' (k + 1) - schrodPoly q' k := rfl
        _ = (X - C (q' (k + 1))) * schrodPoly q (k + 1) - schrodPoly q' k := by rw [h1]
    obtain ⟨hqk, h0⟩ := monic_step_unique hm hd hR hR' heq
    intro j hj
    by_cases hje : j = k + 1
    · subst hje; exact hqk
    · exact ih h1 h0 j (by omega)

/-- Left-to-right peeling: `(schrodPoly q r, schrodPoly (shiftPot q 1) (r - 1))` uniquely
determines all entries `q 0, ..., q (r - 1)`. -/
private lemma schrodPoly_left_pair_unique :
    ∀ (r : ℕ) (q q' : ℕ → ℝ), 1 ≤ r →
      schrodPoly q r = schrodPoly q' r →
      schrodPoly (shiftPot q 1) (r - 1) = schrodPoly (shiftPot q' 1) (r - 1) →
      ∀ j < r, q j = q' j := by
  intro r
  induction r with
  | zero => intro _ _ hr; omega
  | succ r ih =>
    intro q q' _ hP hS
    match r with
    | 0 =>
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [schrodPoly] at hP
      have hc := congrArg (fun p : ℝ[X] => p.eval 0) hP
      simpa only [eval_sub, eval_X, eval_C, zero_sub, neg_inj] using hc
    | r + 1 =>
      rw [show r + 1 + 1 - 1 = r + 1 by omega] at hS
      rw [schrodPoly_left_recurrence q r, schrodPoly_left_recurrence q' r] at hP
      obtain ⟨hmS, hdS⟩ := schrodPoly_monic_and_natDegree (shiftPot q 1) (r + 1)
      obtain ⟨hmT, hdT⟩ := schrodPoly_monic_and_natDegree (shiftPot q 2) r
      obtain ⟨hmT', hdT'⟩ := schrodPoly_monic_and_natDegree (shiftPot q' 2) r
      have hT : (schrodPoly (shiftPot q 2) r).degree < ((r + 1 : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree hmT.ne_zero, hdT]; exact_mod_cast (by omega : r < r + 1)
      have hT' : (schrodPoly (shiftPot q' 2) r).degree < ((r + 1 : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree hmT'.ne_zero, hdT']; exact_mod_cast (by omega : r < r + 1)
      have heq : (X - C (q 0)) * schrodPoly (shiftPot q 1) (r + 1) - schrodPoly (shiftPot q 2) r =
          (X - C (q' 0)) * schrodPoly (shiftPot q 1) (r + 1) - schrodPoly (shiftPot q' 2) r := by
        calc (X - C (q 0)) * schrodPoly (shiftPot q 1) (r + 1) - schrodPoly (shiftPot q 2) r
            = (X - C (q' 0)) * schrodPoly (shiftPot q' 1) (r + 1) -
                schrodPoly (shiftPot q' 2) r := hP
          _ = (X - C (q' 0)) * schrodPoly (shiftPot q 1) (r + 1) -
                schrodPoly (shiftPot q' 2) r := by rw [hS]
      obtain ⟨hq0, hT_eq⟩ := monic_step_unique hmS hdS hT hT' heq
      have hshift_eq : shiftPot (shiftPot q 1) 1 = shiftPot q 2 := by
        funext j; simp [shiftPot]; ring_nf
      have hshift_eq' : shiftPot (shiftPot q' 1) 1 = shiftPot q' 2 := by
        funext j; simp [shiftPot]; ring_nf
      have hrec := ih (shiftPot q 1) (shiftPot q' 1) (by omega) hS
        (by rw [show r + 1 - 1 = r by omega, hshift_eq, hshift_eq']; exact hT_eq)
      intro j hj
      match j with
      | 0 => exact hq0
      | j + 1 =>
        have h := hrec j (by omega)
        simpa only [shiftPot, add_comm] using h

/-- **Exact Nonlinear Discrete Borg Two-Spectrum Uniqueness (`∀ n ≥ 1`, any `α ≠ 0`):**
if two `n × n` discrete Schrödinger matrices `schrodMatrix q n` and `schrodMatrix q' n` have the
same Dirichlet characteristic polynomial AND the same Robin / rank-1 perturbed characteristic
polynomial `P_n + α P_{n-1}` for ANY `α ≠ 0`, then `q j = q' j` for all `j < n`. -/
theorem discrete_borg_two_spectrum_uniqueness {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ≠ 0)
    {q q' : ℕ → ℝ}
    (hDir : (schrodMatrix q n).charpoly = (schrodMatrix q' n).charpoly)
    (hRob : (schrodMatrix q n).charpoly + C α * (schrodMatrix q (n - 1)).charpoly =
      (schrodMatrix q' n).charpoly + C α * (schrodMatrix q' (n - 1)).charpoly) :
    ∀ j < n, q j = q' j := by
  rw [schrodMatrix_charpoly_eq_schrodPoly, schrodMatrix_charpoly_eq_schrodPoly] at hDir
  rw [schrodMatrix_charpoly_eq_schrodPoly, schrodMatrix_charpoly_eq_schrodPoly,
    schrodMatrix_charpoly_eq_schrodPoly, schrodMatrix_charpoly_eq_schrodPoly, hDir] at hRob
  have hmul : C α * schrodPoly q (n - 1) = C α * schrodPoly q' (n - 1) := by
    linear_combination hRob
  have hsub : schrodPoly q (n - 1) = schrodPoly q' (n - 1) :=
    mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hα) hmul
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel] at hsub
  exact schrodPoly_pair_unique k hDir hsub

/-- **Exact Nonlinear Sharp Discrete Hochstadt–Lieberman Half-Potential Uniqueness
(`∀ 1 ≤ m, m ≤ n ≤ 2 m + 1`):**
if two potentials `q, q' : ℕ → ℝ` agree on the left half (`∀ j < m, q j = q' j`) and their
`n × n` discrete Schrödinger matrices (`m ≤ n ≤ 2 m + 1`) have the SAME single Dirichlet
characteristic polynomial `(schrodMatrix q n).charpoly = (schrodMatrix q' n).charpoly`, then
`q j = q' j` for ALL `j < n`! -/
theorem discrete_hochstadt_lieberman_half_potential_uniqueness {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hn_le : n ≤ 2 * m + 1)
    {q q' : ℕ → ℝ}
    (hhalf : ∀ j < m, q j = q' j)
    (hDir : (schrodMatrix q n).charpoly = (schrodMatrix q' n).charpoly) :
    ∀ j < n, q j = q' j := by
  by_cases heq_mn : m = n
  · subst heq_mn; exact hhalf
  · have hlt_mn : m < n := lt_of_le_of_ne hmn heq_mn
    set r : ℕ := n - m
    have hr1 : 1 ≤ r := by omega
    have hr_le : r ≤ m + 1 := by omega
    have hnr : m + r = n := by omega
    rw [schrodMatrix_charpoly_eq_schrodPoly, schrodMatrix_charpoly_eq_schrodPoly, ← hnr] at hDir
    rw [schrodPoly_split_identity q hm hr1, schrodPoly_split_identity q' hm hr1] at hDir
    have hPm_eq : schrodPoly q m = schrodPoly q' m := schrodPoly_congr hhalf
    have hPm1_eq : schrodPoly q (m - 1) = schrodPoly q' (m - 1) :=
      schrodPoly_congr fun j hj => hhalf j (by omega)
    rw [← hPm_eq, ← hPm1_eq] at hDir
    set R := schrodPoly (shiftPot q m) r
    set R' := schrodPoly (shiftPot q' m) r
    set S := schrodPoly (shiftPot q (m + 1)) (r - 1)
    set S' := schrodPoly (shiftPot q' (m + 1)) (r - 1)
    have hbal : schrodPoly q m * (R - R') = schrodPoly q (m - 1) * (S - S') := by
      linear_combination hDir
    have hdvd_mul : schrodPoly q m ∣ schrodPoly q (m - 1) * (S - S') :=
      ⟨R - R', hbal.symm⟩
    have hcop : IsCoprime (schrodPoly q m) (schrodPoly q (m - 1)) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [Nat.add_sub_cancel]
      exact schrodPoly_isCoprime q k
    have hdvd : schrodPoly q m ∣ (S - S') := hcop.dvd_of_dvd_mul_left hdvd_mul
    -- Degree bound: both S and S' are monic of degree r - 1 ≤ m, so deg(S - S') < m = deg P_m!
    obtain ⟨hmP, hdP⟩ := schrodPoly_monic_and_natDegree q m
    obtain ⟨hmS, hdS⟩ := schrodPoly_monic_and_natDegree (shiftPot q (m + 1)) (r - 1)
    obtain ⟨hmS', hdS'⟩ := schrodPoly_monic_and_natDegree (shiftPot q' (m + 1)) (r - 1)
    have hS_eq : S = S' := by
      by_contra hne
      have hsub_ne : S - S' ≠ 0 := sub_ne_zero.mpr hne
      have hdeg_le : (schrodPoly q m).natDegree ≤ (S - S').natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hsub_ne
      rw [hdP] at hdeg_le
      by_cases hrm : r - 1 < m
      · have hdeg_lt : (S - S').natDegree ≤ r - 1 :=
          (natDegree_sub_le S S').trans (by rw [hdS, hdS']; exact max_le le_rfl le_rfl)
        omega
      · have hrm_eq : r - 1 = m := by omega
        -- Both S and S' are monic of degree m ⇒ their X^m leading terms cancel!
        have hlt : (S - S').natDegree < m := by
          have hcoeff : (S - S').coeff m = 0 := by
            have h1 : S.coeff m = 1 := by
              have hd : S.natDegree = m := hdS.trans hrm_eq
              rw [← hd]; exact hmS.leadingCoeff
            have h2 : S'.coeff m = 1 := by
              have hd : S'.natDegree = m := hdS'.trans hrm_eq
              rw [← hd]; exact hmS'.leadingCoeff
            rw [coeff_sub, h1, h2, sub_self]
          have hle : (S - S').natDegree ≤ m :=
            (natDegree_sub_le S S').trans (by rw [hdS, hdS', hrm_eq]; exact max_le le_rfl le_rfl)
          refine lt_of_le_of_ne hle fun heqm => ?_
          have hlc : (S - S').leadingCoeff = 0 := by rw [leadingCoeff, heqm, hcoeff]
          exact hsub_ne (leadingCoeff_eq_zero.mp hlc)
        omega
    rw [hS_eq, sub_self, mul_zero] at hbal
    have hR_eq : R = R' :=
      sub_eq_zero.mp ((mul_eq_zero.mp hbal).resolve_left hmP.ne_zero)
    have hsh1 : shiftPot (shiftPot q m) 1 = shiftPot q (m + 1) := by
      funext j; simp [shiftPot]; ring_nf
    have hsh1' : shiftPot (shiftPot q' m) 1 = shiftPot q' (m + 1) := by
      funext j; simp [shiftPot]; ring_nf
    have hright := schrodPoly_left_pair_unique r (shiftPot q m) (shiftPot q' m) hr1 hR_eq
      (by rw [hsh1, hsh1']; exact hS_eq)
    intro j hj
    by_cases hjm : j < m
    · exact hhalf j hjm
    · have h := hright (j - m) (by omega)
      dsimp only [shiftPot] at h
      rwa [show m + (j - m) = j by omega] at h

/-- A monic polynomial `P : ℝ[X]` of degree `d ≥ 1` becomes positive for sufficiently large `x`
and has sign `(-1)^d` for sufficiently negative `x`. -/
private lemma monic_exists_large_pos_and_neg {P : ℝ[X]} (hmon : P.Monic) (hd : 1 ≤ P.natDegree)
    (a b : ℝ) :
    (∃ R : ℝ, b < R ∧ 0 < P.eval R) ∧
    (∃ L : ℝ, L < a ∧ 0 < (-1 : ℝ) ^ P.natDegree * P.eval L) := by
  set d : ℕ := P.natDegree
  set M : ℝ := ∑ i ∈ Finset.range d, |P.coeff i|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdecomp : ∀ x : ℝ, P.eval x = x ^ d + ∑ i ∈ Finset.range d, P.coeff i * x ^ i := fun x => by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    congr 1
    have hlc : P.coeff d = 1 := hmon.leadingCoeff
    rw [hlc, one_mul]
  have htail_bd : ∀ x : ℝ, 1 ≤ |x| →
      |∑ i ∈ Finset.range d, P.coeff i * x ^ i| ≤ M * |x| ^ (d - 1) := fun x hx1 => by
    calc |∑ i ∈ Finset.range d, P.coeff i * x ^ i|
        ≤ ∑ i ∈ Finset.range d, |P.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range d, |P.coeff i| * |x| ^ (d - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_pow]
          have hilt : i ≤ d - 1 := by have := Finset.mem_range.mp hi; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hilt) (abs_nonneg _)
      _ = M * |x| ^ (d - 1) := (Finset.sum_mul _ _ _).symm
  constructor
  · set R : ℝ := max (max b 1) (M + 1) + 1
    have hbR : b < R := by
      have : b ≤ max (max b 1) (M + 1) := le_trans (le_max_left b 1) (le_max_left _ _)
      linarith
    have hR1 : 1 ≤ R := by
      have : (1 : ℝ) ≤ max (max b 1) (M + 1) := le_trans (le_max_right b 1) (le_max_left _ _)
      linarith
    have hRM : M < R := by
      have : M + 1 ≤ max (max b 1) (M + 1) := le_max_right _ _
      linarith
    refine ⟨R, hbR, ?_⟩
    rw [hdecomp R]
    have h1 := htail_bd R (by rw [abs_of_pos (by linarith : 0 < R)]; exact hR1)
    rw [abs_of_pos (by linarith : 0 < R)] at h1
    have hpow : R ^ d = R * R ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    have hle := (abs_le.mp h1).1
    have hpow_pos : 0 < R ^ (d - 1) := pow_pos (by linarith : 0 < R) _
    nlinarith
  · set S : ℝ := max (max (-a) 1) (M + 1) + 1
    set L : ℝ := -S
    have hLa : L < a := by
      have : -a ≤ max (max (-a) 1) (M + 1) := le_trans (le_max_left _ _) (le_max_left _ _)
      dsimp only [L, S]; linarith
    have hS1 : 1 ≤ S := by
      have : (1 : ℝ) ≤ max (max (-a) 1) (M + 1) := le_trans (le_max_right _ _) (le_max_left _ _)
      dsimp only [S]; linarith
    have hSM : M < S := by
      have : M + 1 ≤ max (max (-a) 1) (M + 1) := le_max_right _ _
      dsimp only [S]; linarith
    refine ⟨L, hLa, ?_⟩
    rw [hdecomp L, mul_add]
    have hsign_pow : (-1 : ℝ) ^ d * L ^ d = S ^ d := by
      dsimp only [L]
      rw [← mul_pow]
      have : (-1 : ℝ) * -S = S := by ring
      rw [this]
    rw [hsign_pow]
    have habsL : |L| = S := by dsimp only [L]; rw [abs_neg, abs_of_pos (by linarith : 0 < S)]
    have h1 := htail_bd L (by rw [habsL]; exact hS1)
    rw [habsL] at h1
    have habs_sign : |(-1 : ℝ) ^ d * ∑ i ∈ Finset.range d, P.coeff i * L ^ i| ≤
        M * S ^ (d - 1) := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact h1
    have hpow : S ^ d = S * S ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    have hle := (abs_le.mp habs_sign).1
    have hpow_pos : 0 < S ^ (d - 1) := pow_pos (by linarith : 0 < S) _
    nlinarith

/-- Any monic polynomial of degree `n` vanishing at `n` strictly increasing real points `μ`
factors identically as `P = ∏ i : Fin n, (X - C (μ i))`. -/
private lemma monic_eq_prod_X_sub_C_of_roots {n : ℕ} {P : ℝ[X]} (hmon : P.Monic)
    (hdeg : P.natDegree = n) {μ : Fin n → ℝ} (hmono : StrictMono μ)
    (hroots : ∀ i : Fin n, P.eval (μ i) = 0) :
    P = ∏ i : Fin n, (X - C (μ i)) := by
  have hdvd : ∀ s : Finset (Fin n), (∏ i ∈ s, (X - C (μ i))) ∣ P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hcop : IsCoprime (X - C (μ a)) (∏ i ∈ s, (X - C (μ i))) := by
        refine IsCoprime.prod_right fun i hi => ?_
        have hne : μ a ≠ μ i := fun h => ha (hmono.injective h ▸ hi)
        refine ⟨C ((μ i - μ a)⁻¹), C (-(μ i - μ a)⁻¹), ?_⟩
        have hnz : μ i - μ a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
        have hcalc : C (μ i - μ a)⁻¹ * (X - C (μ a)) + C (-(μ i - μ a)⁻¹) * (X - C (μ i)) =
            C ((μ i - μ a)⁻¹ * (μ i - μ a)) := by
          simp only [map_mul, map_neg, map_sub]; ring
        rw [hcalc, inv_mul_cancel₀ hnz, map_one]
      have ha_dvd : (X - C (μ a)) ∣ P := Polynomial.dvd_iff_isRoot.mpr (hroots a)
      exact hcop.mul_dvd ha_dvd ih
  obtain ⟨Q, hQ⟩ := hdvd Finset.univ
  have hprod_mon : (∏ i : Fin n, (X - C (μ i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (μ i)
  have hprod_deg : (∏ i : Fin n, (X - C (μ i))).natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (μ i))]
    simp
  have hQ_ne : Q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hQ; exact hmon.ne_zero hQ
  have hQ_deg : Q.natDegree = 0 := by
    have h := congrArg Polynomial.natDegree hQ
    rw [hdeg, hprod_mon.natDegree_mul' hQ_ne, hprod_deg] at h
    omega
  have hQ_lc : Q.leadingCoeff = 1 := by
    have h := congrArg Polynomial.leadingCoeff hQ
    rw [hmon.leadingCoeff, leadingCoeff_mul, hprod_mon.leadingCoeff, one_mul] at h
    exact h.symm
  have hQ1 : Q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg]
    have : Q.coeff 0 = 1 := by simpa only [leadingCoeff, hQ_deg] using hQ_lc
    rw [this, map_one]
  rw [hQ, hQ1, mul_one]

/-- **Strict Real Simplicity and Sturm Interlacing of Discrete 1D Schrödinger Eigenvalues:**
for EVERY `n ≥ 1` and ANY real potential `q : ℕ → ℝ`, `schrodPoly q n` has `n` strictly
increasing real roots `r 0 < r 1 < ... < r (n - 1)` satisfying the exact Sturm sign alternation
`0 < (-1)^(n - 1 - j) * (schrodPoly q (n - 1)).eval (r j)`. -/
theorem schrodPoly_real_simple_interlacing (q : ℕ → ℝ) :
    ∀ n : ℕ, 1 ≤ n →
      ∃ r : Fin n → ℝ, StrictMono r ∧
        (∀ j : Fin n, (schrodPoly q n).eval (r j) = 0) ∧
        (∀ j : Fin n, 0 < (-1 : ℝ) ^ (n - 1 - j.val) * (schrodPoly q (n - 1)).eval (r j)) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- n = k + 1; induct on k
  induction k with
  | zero =>
    refine ⟨fun _ => q 0, fun i j hij => by omega, fun j => ?_, fun j => ?_⟩
    · simp [schrodPoly]
    · simp [schrodPoly]
  | succ k ih =>
    obtain ⟨μ, hμ_mono, hμ_roots, hμ_sign⟩ := ih (by omega)
    -- Evaluate P_{k+2} at the k + 1 roots μ_j of P_{k+1}: P_{k+2}(μ_j) = -P_k(μ_j)!
    have hP2_at_μ : ∀ j : Fin (k + 1),
        0 < (-1 : ℝ) ^ (k + 1 - j.val) * (schrodPoly q (k + 2)).eval (μ j) := fun j => by
      have hev : (schrodPoly q (k + 2)).eval (μ j) = -(schrodPoly q k).eval (μ j) := by
        simp only [schrodPoly, eval_sub, eval_mul, hμ_roots j, mul_zero, zero_sub]
      rw [hev]
      have hpow : (-1 : ℝ) ^ (k + 1 - j.val) = -((-1 : ℝ) ^ (k - j.val)) := by
        rw [show k + 1 - j.val = (k - j.val) + 1 by omega, pow_succ]; ring
      rw [hpow, neg_mul_neg]
      have h := hμ_sign j
      simpa only [Nat.add_sub_cancel] using h
    -- Obtain outer bounds L < μ 0 and R > μ (last) with opposite signs for P_{k+2}
    obtain ⟨hm2, hd2⟩ := schrodPoly_monic_and_natDegree q (k + 2)
    have hbounds := monic_exists_large_pos_and_neg hm2 (by omega)
      (μ ⟨0, by omega⟩) (μ ⟨k, by omega⟩)
    obtain ⟨⟨R, hR_gt, hR_pos⟩, ⟨L, hL_lt, hL_sign⟩⟩ := hbounds
    rw [hd2] at hL_sign
    -- Helper: opposite-sign IVT on (a, b) yields an interior root of P_{k+2}
    have hivt : ∀ a b : ℝ, a < b →
        ((schrodPoly q (k + 2)).eval a < 0 ∧ 0 < (schrodPoly q (k + 2)).eval b ∨
         0 < (schrodPoly q (k + 2)).eval a ∧ (schrodPoly q (k + 2)).eval b < 0) →
        ∃ x ∈ Ioo a b, (schrodPoly q (k + 2)).eval x = 0 := fun a b hab hsign => by
      have hcont : ContinuousOn (fun x => (schrodPoly q (k + 2)).eval x) (Icc a b) :=
        (schrodPoly q (k + 2)).continuous.continuousOn
      rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact intermediate_value_Ioo hab.le hcont ⟨ha, hb⟩
      · exact intermediate_value_Ioo' hab.le hcont ⟨hb, ha⟩
    have hopp : ∀ (s : ℕ) (x y : ℝ),
        0 < (-1 : ℝ) ^ (s + 1) * x → 0 < (-1 : ℝ) ^ s * y →
        (x < 0 ∧ 0 < y ∨ 0 < x ∧ y < 0) := fun s x y hx hy => by
      rcases Nat.even_or_odd s with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have h1 : (-1 : ℝ) ^ (t + t) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        have h2 : (-1 : ℝ) ^ (t + t + 1) = -1 := by rw [pow_succ, h1]; norm_num
        rw [h2] at hx; rw [h1] at hy
        left; exact ⟨by linarith, by linarith⟩
      · have h1 : (-1 : ℝ) ^ (2 * t + 1) = -1 := by
          rw [pow_succ, pow_mul]; norm_num
        have h2 : (-1 : ℝ) ^ (2 * t + 1 + 1) = 1 := by rw [pow_succ, h1]; norm_num
        rw [h2] at hx; rw [h1] at hy
        right; exact ⟨by linarith, by linarith⟩
    -- Build interlaced roots r_0 < μ_0 < r_1 < μ_1 < ... < μ_k < r_{k+1}!
    have hex_root : ∀ j : Fin (k + 2),
        ∃ x : ℝ, (schrodPoly q (k + 2)).eval x = 0 ∧
          (∀ h1 : 0 < j.val, μ ⟨j.val - 1, by omega⟩ < x) ∧
          (∀ h2 : j.val < k + 1, x < μ ⟨j.val, h2⟩) := fun j => by
      by_cases hj0 : j.val = 0
      · obtain ⟨x, hxIoo, hxe⟩ := hivt L (μ ⟨0, by omega⟩) hL_lt
          (hopp (k + 1) _ _ hL_sign (by simpa only [Nat.sub_zero] using hP2_at_μ ⟨0, by omega⟩))
        refine ⟨x, hxe, fun h => by omega, fun h2 => ?_⟩
        have heq : (⟨j.val, h2⟩ : Fin (k + 1)) = ⟨0, by omega⟩ := Fin.ext hj0
        rw [heq]; exact hxIoo.2
      · by_cases hjl : j.val = k + 1
        · have hR_sign : 0 < (-1 : ℝ) ^ (0 : ℕ) * (schrodPoly q (k + 2)).eval R := by
            simpa using hR_pos
          have hμk : 0 < (-1 : ℝ) ^ (1 : ℕ) * (schrodPoly q (k + 2)).eval (μ ⟨k, by omega⟩) := by
            simpa only [show k + 1 - k = 1 by omega] using hP2_at_μ ⟨k, by omega⟩
          obtain ⟨x, hxIoo, hxe⟩ := hivt (μ ⟨k, by omega⟩) R hR_gt (hopp 0 _ _ hμk hR_sign)
          refine ⟨x, hxe, fun _ => ?_, fun h => by omega⟩
          have heq : (⟨j.val - 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq]; exact hxIoo.1
        · have hlt_μ : μ ⟨j.val - 1, by omega⟩ < μ ⟨j.val, by omega⟩ :=
            hμ_mono (show (⟨j.val - 1, by omega⟩ : Fin (k + 1)) < ⟨j.val, by omega⟩ by
              change j.val - 1 < j.val; omega)
          have h1 := hP2_at_μ ⟨j.val - 1, by omega⟩
          have h2 := hP2_at_μ ⟨j.val, by omega⟩
          have hpow_eq : k + 1 - (j.val - 1) = (k + 1 - j.val) + 1 := by omega
          rw [hpow_eq] at h1
          obtain ⟨x, hxIoo, hxe⟩ := hivt _ _ hlt_μ (hopp (k + 1 - j.val) _ _ h1 h2)
          exact ⟨x, hxe, fun _ => hxIoo.1, fun _ => hxIoo.2⟩
    choose r hr_eval hr_lb hr_ub using hex_root
    -- Factor P_{k+1} = ∏ i, (X - C (μ i)) to read off the exact sign at every r j!
    obtain ⟨hm1, hd1⟩ := schrodPoly_monic_and_natDegree q (k + 1)
    have hP1_fac : schrodPoly q (k + 1) = ∏ i : Fin (k + 1), (X - C (μ i)) :=
      monic_eq_prod_X_sub_C_of_roots hm1 hd1 hμ_mono hμ_roots
    refine ⟨r, ?_, hr_eval, ?_⟩
    · intro i j hij
      have hi_lt : i.val < k + 1 := by have := j.2; omega
      have hj_pos : 0 < j.val := by omega
      have h1 : r i < μ ⟨i.val, hi_lt⟩ := hr_ub i hi_lt
      have h2 : μ ⟨j.val - 1, by omega⟩ < r j := hr_lb j hj_pos
      have h3 : μ ⟨i.val, hi_lt⟩ ≤ μ ⟨j.val - 1, by omega⟩ := by
        by_cases he : i.val = j.val - 1
        · exact le_of_eq (congrArg μ (Fin.ext he))
        · exact (hμ_mono (show (⟨i.val, hi_lt⟩ : Fin (k + 1)) < ⟨j.val - 1, by omega⟩ by
            change i.val < j.val - 1; omega)).le
      linarith
    · intro j
      rw [show k + 1 + 1 - 1 = k + 1 by omega, hP1_fac, Polynomial.eval_prod]
      simp only [eval_sub, eval_X, eval_C]
      have hprod_sign : (-1 : ℝ) ^ (k + 1 - j.val) * ∏ i : Fin (k + 1), (r j - μ i) =
          ∏ i : Fin (k + 1), if i.val < j.val then (r j - μ i) else -(r j - μ i) := by
        have hcount : (Finset.univ.filter (fun i : Fin (k + 1) => ¬ (i.val < j.val))).card =
            k + 1 - j.val := by
          have hbij : Finset.univ.filter (fun i : Fin (k + 1) => ¬ (i.val < j.val)) =
              (Finset.Ico j.val (k + 1)).attach.image
                (fun x => (⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ : Fin (k + 1))) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
            constructor
            · intro hi; exact ⟨i.val, ⟨by omega, i.2⟩, Fin.ext rfl⟩
            · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩; dsimp; omega
          rw [hbij, Finset.card_image_of_injective]
          · rw [Finset.card_attach, Nat.card_Ico]
          · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
        have hfac : ∀ i : Fin (k + 1),
            (if i.val < j.val then (r j - μ i) else -(r j - μ i)) =
              (if i.val < j.val then (1 : ℝ) else -1) * (r j - μ i) := fun i => by
          split_ifs <;> ring
        simp_rw [hfac, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hcount]
      rw [hprod_sign]
      refine Finset.prod_pos fun i _ => ?_
      split_ifs with hij
      · have hjpos : 0 < j.val := by omega
        have h1 : μ ⟨j.val - 1, by omega⟩ < r j := hr_lb j hjpos
        have h2 : μ i ≤ μ ⟨j.val - 1, by omega⟩ := by
          by_cases he : i.val = j.val - 1
          · exact le_of_eq (congrArg μ (Fin.ext he))
          · exact (hμ_mono (show i < ⟨j.val - 1, by omega⟩ by
              change i.val < j.val - 1; omega)).le
        linarith
      · have hjlt : j.val < k + 1 := by have := i.2; omega
        have h1 : r j < μ ⟨j.val, hjlt⟩ := hr_ub j hjlt
        have h2 : μ ⟨j.val, hjlt⟩ ≤ μ i := by
          by_cases he : j.val = i.val
          · exact le_of_eq (congrArg μ (Fin.ext he))
          · exact (hμ_mono (show (⟨j.val, hjlt⟩ : Fin (k + 1)) < i by
              change j.val < i.val; omega)).le
        linarith

/-- **Exact Nonlinear Discrete Symmetric Single-Spectrum Uniqueness (`∀ n ≥ 1`):**
if `q, q' : ℕ → ℝ` are BOTH symmetric on `0, ..., n - 1` (`q (n - 1 - j) = q j` and
`q' (n - 1 - j) = q' j`) and their `n × n` discrete Schrödinger matrices share the SAME SINGLE
Dirichlet characteristic polynomial `(schrodMatrix q n).charpoly = (schrodMatrix q' n).charpoly`,
then `q j = q' j` for ALL `j < n`!

Proved via the Christoffel–Darboux determinant identity `P_{n-1}(λ_j)² = 1` + Sturm sign
interlacing `(-1)^(n - 1 - j) P_{n-1}(λ_j) > 0`, which uniquely determines `P_{n-1}` at all `n`
distinct real eigenvalues `λ_j` and reduces to `discrete_borg_two_spectrum_uniqueness`. -/
theorem discrete_symmetric_single_spectrum_uniqueness {n : ℕ} (hn : 1 ≤ n)
    {q q' : ℕ → ℝ}
    (hsym : ∀ j < n, q (n - 1 - j) = q j)
    (hsym' : ∀ j < n, q' (n - 1 - j) = q' j)
    (hDir : (schrodMatrix q n).charpoly = (schrodMatrix q' n).charpoly) :
    ∀ j < n, q j = q' j := by
  by_cases hn1 : n = 1
  · subst hn1
    rw [schrodMatrix_charpoly_eq_schrodPoly, schrodMatrix_charpoly_eq_schrodPoly] at hDir
    exact schrodPoly_pair_unique 0 hDir rfl
  · have hn2 : 2 ≤ n := by omega
    rw [schrodMatrix_charpoly_eq_schrodPoly, schrodMatrix_charpoly_eq_schrodPoly] at hDir
    -- Step 1: Symmetry implies schrodPoly (shiftPot q 1) (n - 1) = schrodPoly q (n - 1)!
    have hS_eq_P : ∀ (p : ℕ → ℝ), (∀ j < n, p (n - 1 - j) = p j) →
        schrodPoly (shiftPot p 1) (n - 1) = schrodPoly p (n - 1) := fun p hp => by
      have hcongr : schrodPoly (shiftPot p 1) (n - 1) = schrodPoly (revPot p (n - 1)) (n - 1) := by
        refine schrodPoly_congr fun j hj => ?_
        simp only [shiftPot, revPot, hj, ↓reduceIte]
        have h1 := hp (1 + j) (by omega)
        rw [show n - 1 - (1 + j) = n - 1 - 1 - j by omega] at h1
        exact h1.symm
      rw [hcongr, schrodPoly_revPot_eq]
    -- Step 2: Obtain the n strictly increasing real roots r_0 < ... < r_{n-1} of P_n(q) = P_n(q')
    obtain ⟨r, hr_mono, hr_roots, hr_sign⟩ := schrodPoly_real_simple_interlacing q n hn
    obtain ⟨r', hr'_mono, hr'_roots, hr'_sign⟩ := schrodPoly_real_simple_interlacing q' n hn
    -- Both r and r' list all n distinct roots of the same degree-n polynomial ⇒ r = r'!
    have hr_eq : r = r' := by
      obtain ⟨hmP, hdP⟩ := schrodPoly_monic_and_natDegree q n
      have hfac := monic_eq_prod_X_sub_C_of_roots hmP hdP hr_mono hr_roots
      have hsub : ∀ i : Fin n, ∃ j : Fin n, r' i = r j := fun i => by
        have h0 : (schrodPoly q n).eval (r' i) = 0 := by rw [hDir]; exact hr'_roots i
        rw [hfac, Polynomial.eval_prod] at h0
        obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp h0
        simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
        exact ⟨j, hj⟩
      choose f hf using hsub
      have hf_mono : StrictMono f := fun i j hij => by
        by_contra hle
        push Not at hle
        have h1 : r (f j) ≤ r (f i) := by
          rcases eq_or_lt_of_le hle with he | hlt
          · rw [he]
          · exact (hr_mono hlt).le
        rw [← hf i, ← hf j] at h1
        exact not_lt_of_ge h1 (hr'_mono hij)
      -- Any strictly monotone map Fin n → Fin n is the identity!
      have hf_id : ∀ i : Fin n, f i = i := fun i => by
        have hlb : ∀ k : Fin n, k.val ≤ (f k).val := fun k => by
          rcases k with ⟨k, hk⟩
          induction k with
          | zero => exact Nat.zero_le _
          | succ k ihk =>
            have h1 := ihk (by omega)
            dsimp only at h1 ⊢
            have hlt : f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩ :=
              hf_mono (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ by change k < k + 1; omega)
            change (f ⟨k, by omega⟩).val < (f ⟨k + 1, hk⟩).val at hlt
            omega
        have hub : ∀ d : ℕ, ∀ k : Fin n, k.val + d = n - 1 → (f k).val ≤ k.val := by
          intro d
          induction d with
          | zero =>
            intro k hk
            have := (f k).2; omega
          | succ d ihd =>
            intro k hk
            have h1 := ihd ⟨k.val + 1, by omega⟩ (by dsimp; omega)
            dsimp only at h1
            have hlt : f k < f ⟨k.val + 1, by omega⟩ :=
              hf_mono (show k < ⟨k.val + 1, by omega⟩ by change k.val < k.val + 1; omega)
            change (f k).val < (f ⟨k.val + 1, by omega⟩).val at hlt
            omega
        exact Fin.ext (le_antisymm (hub (n - 1 - i.val) i (by omega)) (hlb i))
      funext i
      rw [hf i, hf_id i]
    subst hr_eq
    -- Step 3: Christoffel-Darboux + symmetry gives P_{n-1}(r j)² = 1 & exact sign!
    have hval_exact : ∀ (p : ℕ → ℝ), (∀ j < n, p (n - 1 - j) = p j) →
        (∀ j : Fin n, (schrodPoly p n).eval (r j) = 0) →
        (∀ j : Fin n, 0 < (-1 : ℝ) ^ (n - 1 - j.val) * (schrodPoly p (n - 1)).eval (r j)) →
        ∀ j : Fin n, (schrodPoly p (n - 1)).eval (r j) = (-1 : ℝ) ^ (n - 1 - j.val) :=
      fun p hp hrt hsgn j => by
        have hcd := congrArg (fun P : ℝ[X] => P.eval (r j))
          (schrodPoly_christoffel_darboux_det p hn2)
        simp only [eval_sub, eval_mul, eval_neg, eval_one, hrt j, zero_mul, zero_sub,
          hS_eq_P p hp] at hcd
        have hsq : ((schrodPoly p (n - 1)).eval (r j)) ^ 2 = 1 := by nlinarith
        have hs := hsgn j
        have hpm : (-1 : ℝ) ^ (n - 1 - j.val) = 1 ∨ (-1 : ℝ) ^ (n - 1 - j.val) = -1 := by
          rcases Nat.even_or_odd (n - 1 - j.val) with ⟨t, ht⟩ | ⟨t, ht⟩
          · left; rw [ht, ← two_mul, pow_mul]; norm_num
          · right; rw [ht, pow_succ, pow_mul]; norm_num
        rcases hpm with h1 | h1
        · rw [h1] at hs ⊢; nlinarith
        · rw [h1] at hs ⊢; nlinarith
    have hmatch : ∀ j : Fin n,
        (schrodPoly q (n - 1) - schrodPoly q' (n - 1)).eval (r j) = 0 := fun j => by
      rw [eval_sub, hval_exact q hsym hr_roots hr_sign j,
        hval_exact q' hsym' hr'_roots hr'_sign j, sub_self]
    -- A polynomial of degree ≤ n - 1 vanishing at n distinct points must be zero!
    have hPm1_eq : schrodPoly q (n - 1) = schrodPoly q' (n - 1) := by
      set D := schrodPoly q (n - 1) - schrodPoly q' (n - 1)
      have hD0 : D = 0 := by
        by_contra hne
        have hcard_le : D.roots.toFinset.card ≤ D.natDegree :=
          (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' D)
        have himg_sub : (Finset.univ.image r) ⊆ D.roots.toFinset := by
          intro x hx
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
          obtain ⟨j, rfl⟩ := hx
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
          exact hmatch j
        have hcard_img : (Finset.univ.image r).card = n := by
          rw [Finset.card_image_of_injective _ hr_mono.injective, Finset.card_fin]
        have hn_le_deg : n ≤ D.natDegree := by
          calc n = (Finset.univ.image r).card := hcard_img.symm
            _ ≤ D.roots.toFinset.card := Finset.card_le_card himg_sub
            _ ≤ D.natDegree := hcard_le
        obtain ⟨_, hd1⟩ := schrodPoly_monic_and_natDegree q (n - 1)
        obtain ⟨_, hd1'⟩ := schrodPoly_monic_and_natDegree q' (n - 1)
        have hdeg_le : D.natDegree ≤ n - 1 :=
          (natDegree_sub_le _ _).trans (by rw [hd1, hd1']; exact max_le le_rfl le_rfl)
        omega
      exact sub_eq_zero.mp hD0
    exact discrete_borg_two_spectrum_uniqueness hn one_ne_zero
      (by rw [schrodMatrix_charpoly_eq_schrodPoly, schrodMatrix_charpoly_eq_schrodPoly]; exact hDir)
      (by rw [schrodMatrix_charpoly_eq_schrodPoly, schrodMatrix_charpoly_eq_schrodPoly,
        schrodMatrix_charpoly_eq_schrodPoly, schrodMatrix_charpoly_eq_schrodPoly, hDir, hPm1_eq])

end DiscreteInverseSpectral1D

/-! ## Section 4: Explicit Trace / Leading-Entry Stability & Unified Capstone (AH41) -/

section TraceStabilityAndCapstone

/-- **Exact Trace Identity & Explicit Boundary-Entry Stability for Discrete Borg Reconstruction:**
for every `n ≥ 1`:
1. The sub-leading coefficient of `(schrodMatrix q n).charpoly` equals minus the total potential
   trace: `(schrodMatrix q n).charpoly.coeff (n - 1) = -∑ j : Fin n, q j.val`.
2. Consequently, for `n ≥ 2`, the boundary potential entry `q (n - 1)` is given explicitly by
   `P_{n-1}.coeff (n - 2) - P_n.coeff (n - 1)`, yielding exact 1-Lipschitz stability against
   Dirichlet + submatrix characteristic polynomial coefficient perturbations. -/
theorem discrete_borg_trace_and_last_entry_stability :
    (∀ (q : ℕ → ℝ) (n : ℕ), 1 ≤ n →
      (schrodMatrix q n).charpoly.coeff (n - 1) = -(∑ j : Fin n, q j.val)) ∧
    (∀ (q q' : ℕ → ℝ) (n : ℕ), 2 ≤ n →
      |q (n - 1) - q' (n - 1)| ≤
        |(schrodMatrix q n).charpoly.coeff (n - 1) - (schrodMatrix q' n).charpoly.coeff (n - 1)| +
        |(schrodMatrix q (n - 1)).charpoly.coeff (n - 2) -
          (schrodMatrix q' (n - 1)).charpoly.coeff (n - 2)|) := by
  have htrace : ∀ (q : ℕ → ℝ) (n : ℕ), 1 ≤ n →
      (schrodMatrix q n).charpoly.coeff (n - 1) = -(∑ j : Fin n, q j.val) := by
    intro q n hn
    rw [schrodMatrix_charpoly_eq_schrodPoly]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    -- n = k + 1; induct on k
    induction k with
    | zero =>
      simp [schrodPoly]
    | succ k ih =>
      have ih' : (schrodPoly q (k + 1)).coeff k = -(∑ j : Fin (k + 1), q j.val) := by
        simpa only [Nat.add_sub_cancel] using ih (by omega)
      rw [Nat.add_sub_cancel]
      have hrec : schrodPoly q (k + 2) =
          (X - C (q (k + 1))) * schrodPoly q (k + 1) - schrodPoly q k := rfl
      rw [hrec, coeff_sub, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
      obtain ⟨hm1, hd1⟩ := schrodPoly_monic_and_natDegree q (k + 1)
      obtain ⟨hm0, hd0⟩ := schrodPoly_monic_and_natDegree q k
      have hlc1 : (schrodPoly q (k + 1)).coeff (k + 1) = 1 := by
        have h : (schrodPoly q (k + 1)).coeff (k + 1) = (schrodPoly q (k + 1)).leadingCoeff := by
          rw [leadingCoeff, hd1]
        rw [h]; exact hm1.leadingCoeff
      have h0 : (schrodPoly q k).coeff (k + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hd0]; omega)
      rw [ih', hlc1, h0, mul_one, sub_zero]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring
  refine ⟨htrace, fun q q' n hn => ?_⟩
  have hdiff_q : ∀ p : ℕ → ℝ,
      p (n - 1) = (schrodMatrix p (n - 1)).charpoly.coeff (n - 2) -
        (schrodMatrix p n).charpoly.coeff (n - 1) := fun p => by
    have h1 := htrace p n (by omega)
    have h2 := htrace p (n - 1) (by omega)
    rw [show n - 1 - 1 = n - 2 by omega] at h2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show k + 2 - 1 = k + 1 by omega] at h1 h2 ⊢
    rw [show k + 2 - 2 = k by omega] at h2 ⊢
    rw [Fin.sum_univ_castSucc] at h1
    rw [h1, h2]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring
  rw [hdiff_q q, hdiff_q q']
  have hre : ((schrodMatrix q (n - 1)).charpoly.coeff (n - 2) -
        (schrodMatrix q n).charpoly.coeff (n - 1)) -
      ((schrodMatrix q' (n - 1)).charpoly.coeff (n - 2) -
        (schrodMatrix q' n).charpoly.coeff (n - 1)) =
      -((schrodMatrix q n).charpoly.coeff (n - 1) -
        (schrodMatrix q' n).charpoly.coeff (n - 1)) +
      ((schrodMatrix q (n - 1)).charpoly.coeff (n - 2) -
        (schrodMatrix q' (n - 1)).charpoly.coeff (n - 2)) := by ring
  rw [hre]
  calc |-((schrodMatrix q n).charpoly.coeff (n - 1) -
          (schrodMatrix q' n).charpoly.coeff (n - 1)) +
        ((schrodMatrix q (n - 1)).charpoly.coeff (n - 2) -
          (schrodMatrix q' (n - 1)).charpoly.coeff (n - 2))|
      ≤ |-((schrodMatrix q n).charpoly.coeff (n - 1) -
          (schrodMatrix q' n).charpoly.coeff (n - 1))| +
        |(schrodMatrix q (n - 1)).charpoly.coeff (n - 2) -
          (schrodMatrix q' (n - 1)).charpoly.coeff (n - 2)| := abs_add_le _ _
    _ = |(schrodMatrix q n).charpoly.coeff (n - 1) -
          (schrodMatrix q' n).charpoly.coeff (n - 1)| +
        |(schrodMatrix q (n - 1)).charpoly.coeff (n - 2) -
          (schrodMatrix q' (n - 1)).charpoly.coeff (n - 2)| := by rw [abs_neg]

/-- **Capstone Theorem (`AH41`): 1D Inverse Spectral Uniqueness & Quantitative Stability:**
packages all six foundational pillars of continuum and discrete 1D inverse spectral theory:
1. **Continuum Ambarzumian's Theorem (1929):** mean zero + nonnegative Neumann Rayleigh quotient
   forces `q ≡ 0` on `[0, L]`.
2. **Explicit Quantitative Continuum Ambarzumian `L²` Stability:** closed-form `O((δ + ε)^{1/4})`
   `L²([0, L])` stability bound for `C¹` potentials.
3. **Linearized Continuum Borg Uniqueness on `[0, π]`:** both full cosine-moment (two-spectrum)
   and symmetric `sin²(n x)` (single-spectrum) uniqueness.
4. **Exact Nonlinear Discrete Borg Two-Spectrum Uniqueness (`∀ n ≥ 1`):** Dirichlet + Robin
   characteristic polynomials uniquely determine `q 0, ..., q (n - 1)`.
5. **Exact Nonlinear Sharp Discrete Hochstadt–Lieberman Half-Potential Uniqueness
   (`∀ 1 ≤ m, m ≤ n ≤ 2 m + 1`):** left half + single Dirichlet spectrum uniquely determines `q`.
6. **Exact Nonlinear Discrete Symmetric Single-Spectrum Uniqueness (`∀ n ≥ 1`):** symmetry +
   single Dirichlet spectrum uniquely determines `q`. -/
theorem inverse_spectral_uniqueness_1d_capstone :
    -- 1. Continuum Ambarzumian's Theorem
    (∀ (L : ℝ), 0 < L → ∀ (q : ℝ → ℝ), ContinuousOn q (Icc 0 L) →
      ∫ x in (0 : ℝ)..L, q x = 0 →
      (∀ u u' : ℝ → ℝ, (∀ x ∈ Icc 0 L, HasDerivAt u (u' x) x) →
        ContinuousOn u' (Icc 0 L) → u' 0 = 0 → u' L = 0 →
        0 ≤ ∫ x in (0 : ℝ)..L, ((u' x) ^ 2 + q x * (u x) ^ 2)) →
      ∀ x ∈ Icc (0 : ℝ) L, q x = 0) ∧
    -- 2. Explicit Quantitative Continuum Ambarzumian L² Stability
    (∀ (L M M₁ δ ε : ℝ), 0 < L → 0 ≤ M → 0 ≤ M₁ → 0 ≤ ε →
      ∀ (q q' : ℝ → ℝ), ContinuousOn q (Icc 0 L) →
      (∀ x ∈ Icc (0 : ℝ) L, HasDerivAt q (q' x) x) → ContinuousOn q' (Icc 0 L) →
      (∀ x ∈ Icc (0 : ℝ) L, |q x| ≤ M) → (∀ x ∈ Icc (0 : ℝ) L, |q' x| ≤ M₁) →
      |∫ x in (0 : ℝ)..L, q x| ≤ δ →
      (∀ u u' : ℝ → ℝ, (∀ x ∈ Icc 0 L, HasDerivAt u (u' x) x) →
        ContinuousOn u' (Icc 0 L) → u' 0 = 0 → u' L = 0 →
        -ε * ∫ x in (0 : ℝ)..L, (u x) ^ 2 ≤
          ∫ x in (0 : ℝ)..L, ((u' x) ^ 2 + q x * (u x) ^ 2)) →
      ∫ x in (0 : ℝ)..L, (q x) ^ 2 ≤
        M₁ * Real.sqrt (L * (1 + (M + ε) * L ^ 2) * (δ + ε * L)) + δ ^ 2 / L) ∧
    -- 3. Continuum Linearized Borg Uniqueness (Two-Spectrum Cosine + Symmetric Single-Spectrum)
    ((∀ (q : ℝ → ℝ), ContinuousOn q (Icc 0 Real.pi) →
      (∀ n : ℕ, ∫ x in (0 : ℝ)..Real.pi, q x * Real.cos ((n : ℝ) * x) = 0) →
      ∀ x ∈ Icc (0 : ℝ) Real.pi, q x = 0) ∧
     (∀ (q : ℝ → ℝ), ContinuousOn q (Icc 0 Real.pi) →
      (∀ x ∈ Icc (0 : ℝ) Real.pi, q (Real.pi - x) = q x) →
      ∫ x in (0 : ℝ)..Real.pi, q x = 0 →
      (∀ n : ℕ, 1 ≤ n → ∫ x in (0 : ℝ)..Real.pi, q x * (Real.sin ((n : ℝ) * x)) ^ 2 = 0) →
      ∀ x ∈ Icc (0 : ℝ) Real.pi, q x = 0)) ∧
    -- 4. Exact Nonlinear Discrete Borg Two-Spectrum Uniqueness
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : ℝ), α ≠ 0 → ∀ (q q' : ℕ → ℝ),
      (schrodMatrix q n).charpoly = (schrodMatrix q' n).charpoly →
      (schrodMatrix q n).charpoly + C α * (schrodMatrix q (n - 1)).charpoly =
        (schrodMatrix q' n).charpoly + C α * (schrodMatrix q' (n - 1)).charpoly →
      ∀ j < n, q j = q' j) ∧
    -- 5. Exact Nonlinear Sharp Discrete Hochstadt-Lieberman Half-Potential Uniqueness
    (∀ (m n : ℕ), 1 ≤ m → m ≤ n → n ≤ 2 * m + 1 → ∀ (q q' : ℕ → ℝ),
      (∀ j < m, q j = q' j) →
      (schrodMatrix q n).charpoly = (schrodMatrix q' n).charpoly →
      ∀ j < n, q j = q' j) ∧
    -- 6. Exact Nonlinear Discrete Symmetric Single-Spectrum Uniqueness
    (∀ (n : ℕ), 1 ≤ n → ∀ (q q' : ℕ → ℝ),
      (∀ j < n, q (n - 1 - j) = q j) →
      (∀ j < n, q' (n - 1 - j) = q' j) →
      (schrodMatrix q n).charpoly = (schrodMatrix q' n).charpoly →
      ∀ j < n, q j = q' j) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro L hL q hq hm hr
    exact ambarzumian_theorem_1D hL hq hm hr
  · intro L M M₁ δ ε hL hM hM₁ hε q q' hq hqd hq'c hqbd hq'bd hm hr
    exact ambarzumian_quantitative_L2_stability_1D
      hL hM hM₁ hε hq hqd hq'c hqbd hq'bd hm hr
  · intro q hq hm
    exact borg_cosine_moment_uniqueness_1D hq hm
  · intro q hq hs hm hsin
    exact borg_symmetric_single_spectrum_linearized_uniqueness_1D hq hs hm hsin
  · intro n hn α hα q q' hD hR
    exact discrete_borg_two_spectrum_uniqueness hn hα hD hR
  · intro m n hm hmn hle q q' hh hD
    exact discrete_hochstadt_lieberman_half_potential_uniqueness hm hmn hle hh hD
  · intro n hn q q' hs hs' hD
    exact discrete_symmetric_single_spectrum_uniqueness hn hs hs' hD

end TraceStabilityAndCapstone

end InverseSpectral1D
