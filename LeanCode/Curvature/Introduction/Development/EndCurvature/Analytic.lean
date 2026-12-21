import Curvature.Weighted.ExteriorCutoff.Six
import Curvature.Weighted.ExteriorMetric.Dilation
import Curvature.Harmonic.Exterior.Low.Arrays

/-!
# Decay of linear and quadratic expressions in the exterior

For `st:fd208-1:end-curvature`, apply the weighted sixth-power estimate
to each of the two arrays. Pair the resulting tail L⁶ bound with a
uniform L³ bound by interpolation. Only the L⁶ factor needs to decay.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Development.EndCurvature
open Harmonic (X)
open Weighted (exterior vol weight norm_le_weight weight_pos)
open Extension.Ball.Density (D₁)

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {u : X → E} {v : X → F} {C R : ℝ}

structure Energy (u : X → E) (C : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ u (exterior 1)
  value : eLpNorm u 2 (vol (exterior 1)) ≤ ENNReal.ofReal C
  grad : eLpNorm (fun x => weight x • D₁ u x) 2 (vol (exterior 1)) ≤ ENNReal.ofReal C

def cost (u : X → E) (v : X → F) (x : X) :=
  (‖D₁ u x‖ + ‖D₁ v x‖) + (‖u x‖ + ‖v x‖) ^ 2

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem cost_nonneg (u : X → E) (v : X → F) (x : X) : 0 ≤ cost u v x := by
  unfold cost
  positivity

private theorem remove_weight {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} {p : ℝ≥0∞} {r : ℝ} (hR : 2 ≤ R) (hr : r ≤ 2 * R)
    (hf : eLpNorm (fun x => weight x • f x) p (vol (exterior r)) ≤ ENNReal.ofReal C) :
    eLpNorm f p (vol (exterior (2 * R))) ≤ ENNReal.ofReal (C / R) := by
  have hp : 0 < R := by linarith
  have hh : ∀ᵐ x ∂vol (exterior (2 * R)), ‖f x‖ ≤ R⁻¹ * ‖weight x • f x‖ := by
    filter_upwards [ae_restrict_mem (exterior (2 * R)).isOpen.measurableSet] with x hx
    rw [norm_smul, Real.norm_of_nonneg (weight_pos _).le, le_inv_mul_iff₀ hp]
    exact mul_le_mul_of_nonneg_right
      (((show R ≤ 2 * R by linarith).trans_lt hx).le.trans (norm_le_weight _)) (norm_nonneg _)
  have he : (exterior (2 * R) : Set X) ⊆ exterior r := fun _ hx => hr.trans_lt hx
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun x => weight x • f x) hh p).trans ?_
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _ he)).trans hf) _

private theorem square_size {μ : Measure X} {f : X → ℝ} (hf : AEStronglyMeasurable f μ)
    (hC : 0 ≤ C) (hR : 2 ≤ R) (h₂ : eLpNorm f 2 μ ≤ ENNReal.ofReal C)
    (h₆ : eLpNorm f 6 μ ≤ ENNReal.ofReal (C / R)) :
    eLpNorm (f * f) 2 μ ≤ ENNReal.ofReal (C ^ 2 / R) := by
  haveI : ENNReal.HolderTriple 3 6 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  have h₆' := h₆.trans (ENNReal.ofReal_le_ofReal (div_le_self hC (by linarith)))
  have h₃ : eLpNorm f 3 μ ≤ ENNReal.ofReal C := by
    refine (Weighted.three_between hf).trans ((mul_le_mul'
      (ENNReal.rpow_le_rpow h₂ (by norm_num)) (ENNReal.rpow_le_rpow h₆' (by norm_num))).trans_eq ?_)
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  rw [sq, mul_div_assoc, ENNReal.ofReal_mul hC]
  exact (eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := 6) (r := 2) hf hf).trans (mul_le_mul' h₃ h₆)

private theorem pair_size {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
    {f : X → V} {g : X → W} {μ : Measure X} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hC : 0 ≤ C) (h₁ : eLpNorm f p μ ≤ ENNReal.ofReal C)
    (h₂ : eLpNorm g p μ ≤ ENNReal.ofReal C) :
    eLpNorm (fun x => ‖f x‖ + ‖g x‖) p μ ≤ ENNReal.ofReal (2 * C) := by
  refine (eLpNorm_add_le hf.norm hg.norm hp).trans ?_
  rw [eLpNorm_norm, eLpNorm_norm, two_mul, ENNReal.ofReal_add hC hC]
  exact add_le_add h₁ h₂

/-- Uniform in the two finite-dimensional arrays and the radius. -/
theorem tail_cost (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {u : X → E} {v : X → F}, Energy u C → Energy v C →
      ∀ R : ℝ, 2 ≤ R → eLpNorm (cost u v) 2 (vol (exterior (2 * R))) ≤ ENNReal.ofReal (B / R) := by
  obtain ⟨S, hS, hsob⟩ := Weighted.ExteriorCutoff.exterior_six (b := 1) zero_lt_one
  let A := max C (S * (C + C))
  have hA : 0 ≤ A := hC.trans (le_max_left _ _)
  refine ⟨2 * C + (2 * A) ^ 2, by positivity, ?_⟩
  intro u v hu hv R hR
  have hp : 0 < R := by linarith
  let μ := vol (exterior (2 * R))
  have hs : (exterior (2 * R) : Set X) ⊆ exterior 1 :=
    fun _ hx => lt_trans (by linarith : 1 < 2 * R) hx
  have hh {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      {f : X → V} (h : Energy f C) :
      AEStronglyMeasurable f μ ∧ AEStronglyMeasurable (D₁ f) μ ∧
        eLpNorm f 2 μ ≤ ENNReal.ofReal A ∧ eLpNorm f 6 μ ≤ ENNReal.ofReal (A / R) ∧
        eLpNorm (D₁ f) 2 μ ≤ ENNReal.ofReal (C / R) := by
    have hm := h.smooth.continuousOn.aestronglyMeasurable (μ := volume) (exterior 1).isOpen.measurableSet
    have hd := (Weighted.ExteriorCutoff.D₁_smooth h.smooth).continuousOn.aestronglyMeasurable (μ := volume)
      (exterior 1).isOpen.measurableSet
    have hsub : μ ≤ vol (exterior 1) := Measure.restrict_mono_set _ hs
    refine ⟨hm.mono_measure hsub, hd.mono_measure hsub, (eLpNorm_mono_measure _ hsub).trans
      (h.value.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))), ?_,
      remove_weight hR (by linarith) h.grad⟩
    apply remove_weight (r := 2 * 1) hR (by linarith)
    refine (hsob V f h.smooth ⟨hm, h.value.trans_lt ENNReal.ofReal_lt_top⟩
      ⟨Weighted.weight_smooth.continuous.aestronglyMeasurable.smul hd,
      h.grad.trans_lt ENNReal.ofReal_lt_top⟩).trans ?_
    refine (mul_le_mul_right (add_le_add h.value h.grad) _).trans ?_
    rw [← ENNReal.ofReal_add hC hC, ← ENNReal.ofReal_mul hS.le]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  obtain ⟨h₁, h₁', hu₂, hu₆, hd₁⟩ := hh hu
  obtain ⟨h₂, h₂', hv₂, hv₆, hd₂⟩ := hh hv
  let f := fun x => ‖u x‖ + ‖v x‖
  have hf : AEStronglyMeasurable f μ := h₁.norm.add h₂.norm
  have hsq := square_size hf (by positivity : 0 ≤ 2 * A) hR
    (pair_size (by norm_num) h₁ h₂ hA hu₂ hv₂)
    (by rw [mul_div_assoc]; exact pair_size (by norm_num) h₁ h₂ (by positivity) hu₆ hv₆)
  unfold cost
  simp only [sq (‖u _‖ + ‖v _‖)]
  refine (eLpNorm_add_le (h₁'.norm.add h₂'.norm) (hf.mul hf) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
  rw [add_div, mul_div_assoc, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (pair_size (by norm_num) h₁' h₂' (by positivity) hd₁ hd₂) hsq

end Curvature.Development.EndCurvature
