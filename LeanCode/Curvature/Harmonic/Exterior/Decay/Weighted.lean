import Curvature.Weighted.Products

/-!
# Weighted size of an exterior cutoff

For `st:a3-harmonic-order:coordinates`, a smooth coefficient equal to
one beyond the outer radius acts on the full weighted space. Derivatives
of positive order vanish there, so their weight ratios need only be
bounded on the compact closed ball. The resulting constant does not
depend on the input field.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Weighted.ExteriorBound
open Sobolev Mixed


def coefficient (η : X → ℝ) (δ : ℝ) (a b : Index) (x : X) :=
  factor δ a x * ((binomial a b : ℝ) * derivs axis (a-b) η x) * (factor δ b x)⁻¹

def bound (η : X → ℝ) (δ : ℝ) (a b : Index) : ℝ≥0∞ :=
  ⨆ x, ‖coefficient η δ a b x‖ₑ

def slot (η : X → ℝ) (δ : ℝ) (a : Index) : ℝ≥0∞ :=
  ∑ b ∈ subindices a, bound η δ a b

def cost (η : X → ℝ) (δ : ℝ) (s : ℕ) : ℝ≥0∞ :=
  jetCount s * ∑ a : JetIndex s, slot η δ a.val

variable {η : X → ℝ} {a b : Index} {r R : ℝ}

theorem continuous_coefficient (hη : ContDiff ℝ ∞ η) (δ : ℝ) (a b : Index) :
    Continuous (coefficient η δ a b) := by
  have hc : Continuous (derivs axis (a-b) η) := continuousOn_univ.mp
    (smooth_derivs axis hη.contDiffOn isOpen_univ _).continuousOn
  exact ((factor_smooth δ a).continuous.mul (continuous_const.mul hc)).mul
    (invFactor_continuous δ b)

private theorem constant_direction {x : X} (he : η =ᶠ[𝓝 x] fun _ => 1)
    (l : List X) (hl : l ≠ []) : directional l η x = 0 := by
  induction l generalizing x with
  | nil => exact (hl rfl).elim
  | cons v l ih =>
    simp only [directional]
    by_cases h : l = []
    · subst l
      rw [directional,he.fderiv_eq (𝕜 := ℝ),fderiv_const_apply]
      rfl
    have hz : directional l η =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [eventually_eventually_nhds.mpr he] with y hy
      exact ih hy h
    rw [hz.fderiv_eq (𝕜 := ℝ),fderiv_const_apply]
    rfl

theorem finite_bound (hη : ExteriorCutoff r R η) (δ : ℝ) (hb : b ∈ subindices a) :
    bound η δ a b < ⊤ := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : X) R).exists_bound_of_continuousOn
    (continuous_coefficient hη.1 δ a b).continuousOn
  refine lt_of_le_of_lt (b := ENNReal.ofReal (max C (binomial a b : ℝ))) ?_ ENNReal.ofReal_lt_top
  apply iSup_le
  intro x
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  rcases le_or_gt ‖x‖ R with hx|hx
  · exact (hC x (by simpa using hx)).trans (le_max_left _ _)
  have he : η =ᶠ[𝓝 x] fun _ => 1 :=
    ((exterior R).isOpen.eventually_mem (show x ∈ exterior R from hx)).mono
      fun y hy => hη.2.2.2 y hy
  by_cases hab : a = b
  · subst b
    rw [coefficient,show a-a = 0 by ext i; simp,derivs_zero,he.eq_of_nhds,mul_one,mul_comm (factor δ a x),
      mul_assoc,mul_inv_cancel₀ (factor_pos _ _ _).ne',mul_one,Real.norm_of_nonneg (by positivity)]
    exact le_max_right _ _
  have hn : coordinateDirections (a-b) ≠ [] := by
    intro hz
    have hdeg : degree (a-b) = 0 := by
      rw [degree,← coordinateDirections_length,hz,List.length_nil]
    exact hab (le_antisymm (fun i => Nat.sub_eq_zero_iff_le.mp (congrFun (degree_eq_zero.mp hdeg) i))
      (mem_subindices.mp hb))
  rw [coefficient,derivs_axis,constant_direction he _ hn,mul_zero,mul_zero,zero_mul,norm_zero]
  exact le_max_of_le_right (by positivity)

theorem finite_cost (hη : ExteriorCutoff r R η) (δ : ℝ) (s : ℕ) : cost η δ s < ⊤ :=
  ENNReal.mul_lt_top (jetCount_lt_top s) (ENNReal.sum_lt_top.mpr fun _ _ =>
    ENNReal.sum_lt_top.mpr fun _ hb => finite_bound hη δ hb)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Region} {s : ℕ} {δ : ℝ} {f : X → E}

theorem weighted_product (hf : LocalSobolev Ω s f) (hη : ContDiff ℝ ∞ η) (ha : degree a ≤ s) :
    weightedPartial Ω δ a (fun x => η x • f x) =ᵐ[vol Ω]
      ∑ b ∈ subindices a, (fun x => coefficient η δ a b x • weightedPartial Ω δ b f x) := by
  filter_upwards [hf.product_formula hη.contDiffOn ha] with x hx
  rw [weightedPartial,hx,productPartial,Finset.smul_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coefficient,weightedPartial,mul_smul,inv_smul_smul₀ (factor_pos _ _ _).ne',
    mul_smul,mul_smul,Nat.cast_smul_eq_nsmul]

theorem partial_bound (hf : MemWeighted Ω s δ f) (hη : ExteriorCutoff r R η)
    (ha : degree a ≤ s) :
    eLpNorm (weightedPartial Ω δ a (fun x => η x • f x)) 2 (vol Ω) ≤
      slot η δ a * weightedNorm Ω s δ f := by
  have hb (b) (h : b ∈ subindices a) :=
    hf.partial_mem ⟨b,mem_indices.mpr ((degree_mono (mem_subindices.mp h)).trans ha)⟩
  have hm (b) (h : b ∈ subindices a) :
      AEStronglyMeasurable (fun x => coefficient η δ a b x • weightedPartial Ω δ b f x) (vol Ω) :=
    (continuous_coefficient hη.1 δ a b).aestronglyMeasurable.smul (hb b h).1
  rw [eLpNorm_congr_ae (weighted_product hf.1 hη.1 ha),slot,Finset.sum_mul]
  refine (eLpNorm_sum_le hm (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (Finset.sum_le_sum ?_)
  intro b h
  have he (x : X) : ‖coefficient η δ a b x‖ ≤ (bound η δ a b).toReal := by
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono (finite_bound hη δ h).ne (le_iSup (fun y => ‖coefficient η δ a b y‖ₑ) x)
  have hx := hf.partial_le (α := b) ((degree_mono (mem_subindices.mp h)).trans ha)
  have hu := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (f := fun x => coefficient η δ a b x • weightedPartial Ω δ b f x)
    (g := weightedPartial Ω δ b f) (μ := vol Ω) (c := (bound η δ a b).toReal)
    (.of_forall fun x => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (he x) (norm_nonneg _)) 2
  rw [ENNReal.ofReal_toReal (finite_bound hη δ h).ne] at hu
  exact hu.trans (mul_le_mul_right hx _)

theorem weighted_bound (hf : MemWeighted Ω s δ f) (hη : ExteriorCutoff r R η) :
    weightedNorm Ω s δ (fun x => η x • f x) ≤ cost η δ s * weightedNorm Ω s δ f := by
  rw [cost,mul_assoc]
  apply weightedNorm_le_of_partials
  intro a
  exact (partial_bound hf hη (mem_indices.mp a.property)).trans
    (mul_le_mul_left (Finset.single_le_sum (f := fun a : JetIndex s => slot η δ a.val)
      (fun _ _ => zero_le) (Finset.mem_univ a)) _)

end Curvature.Weighted.ExteriorBound
