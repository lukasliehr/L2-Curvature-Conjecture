import Curvature.FIO.Cubes.Bounded
import Curvature.FIO.Cubes.Far
import Curvature.FIO.CubeAverage

/-!
# From translated cubes to the full input

Lemma 26.5 (`fio:cubes`). Choose the side length using the first
moment of the Gram majorant. Only after fixing this side length
choose the common cutoff threshold. The averaged lower bound
holds first on bounded frequencies and then on the full space.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real RealInnerProductSpace ContDiff Topology ComplexConjugate
noncomputable section

namespace Curvature.FIO.Cubes

open Initial.Bounds (D)
open Initial.Differentiate (normalization)
open Initial.PhaseExponential (e)
open Fourier.Normalization (representative)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

theorem side (C : ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧ 0 < L ∧
      √3 / L * (∫ v, ‖v‖ * CubeKernel.weight C v) ≤ 1/16 := by
  let m := ∫ v, ‖v‖ * CubeKernel.weight C v
  let L := 1 + 16 * √3 * |m|
  have hl : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hp := zero_lt_one.trans_le hl
  refine ⟨L,hl,hp,?_⟩
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hp (by norm_num)]
  change √3 * m * 16 ≤ 1 * L
  unfold L
  nlinarith only [mul_le_mul_of_nonneg_left (le_abs_self m) (Real.sqrt_nonneg 3)]

theorem scale_tendsto : Tendsto (fun n : ℕ+ => (n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop

end Curvature.FIO.Cubes

namespace Curvature.FIO.Branch.Data

open Initial.Bounds (D)
open Initial.Differentiate (normalization)
open Initial.PhaseExponential (e)
open Fourier.Normalization (representative)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable (d : Data) (σ : Sign) (N : Scale)

open CubeKernel (weight weight_measurable weight_integrable weight_nonneg moment_integrable)

variable {χ : X → ℝ} (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (he : ∀ x ∈ d.K, χ x = 1) {C : ℝ} (hc : 0 ≤ C)
    (hG : ∀ σ N ξ ζ, ‖d.gram χ σ N ξ ζ‖ ≤ weight C (ξ-ζ))

include hχ hk he hc hG

theorem upper :
    ∃ K : ℝ, 0 < K ∧ ∀ σ N (f : D), ‖d.regularized σ N f‖ ≤ K * ‖f.val‖ := by
  have hh : 0 ≤ ∫ v, weight C v := integral_nonneg (weight_nonneg hc)
  exact ⟨√(1 + ∫ v, weight C v),by positivity,fun σ N =>
    d.bound_by_weight σ N hχ hk he hc (hG σ N)⟩

theorem lower_of_estimates
    (hl : ∀ f : D, 3/4 * ‖f.val‖^2 ≤ ‖d.regularized σ ⊤ f‖^2)
    {c : ℝ} (h₀ : 0 ≤ c)
    (h₂ : ∀ (n : ℕ+) (x : X) {ξ : X}, ξ ≠ 0 →
      ‖fderiv ℝ (fderiv ℝ (d.Φ σ n x)) ξ‖ ≤ c / ‖ξ‖)
    (hY : ∀ (n : ℕ+) {z : X}, z ≠ 0 → ∀ x,
      ‖fderiv ℝ (d.Y σ n z) x - ContinuousLinearMap.id ℝ X‖ ≤ 1/64) :
    ∀ᶠ n : ℕ+ in atTop, ∀ f : Scalar, 1/2 * ‖f‖ ≤ ‖d.extension σ n f‖ := by
  obtain ⟨L,_,hL,hm⟩ := Cubes.side C
  have ht := Cubes.scale_tendsto
  filter_upwards [ht.eventually (eventually_ge_atTop (4 * √3 * L)),
    ht.eventually (eventually_ge_atTop (8 * d.cubeCost L c))] with n hn hn'
  refine Cubes.close_lower fun f => ?_
  have hM : Measurable (Function.uncurry (d.gram χ σ n)) := d.gram_measurable χ hχ hk σ n
  have h := CubeAverage.lower (M := fun a => ‖d.regularized σ n a‖^2) hM
    (weight_measurable C) (weight_nonneg hc) (weight_integrable C) (moment_integrable C)
    (hG σ n) (d.gram_identity σ n χ hχ.continuous hk he) hL hm f
    (d.cube_lower σ hL.le n h₀ (h₂ n) hl (hY n) hn hn' f)
  rw [extend_eq_of_bound d σ n (d.bound_by_weight σ n hχ hk he hc (hG σ n))]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right (by norm_num : ((1:ℝ)/2)^2 ≤ 7/16)
    (sq_nonneg ‖f.val‖)).trans h

end Curvature.FIO.Branch.Data
