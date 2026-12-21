import Curvature.Weighted.ChartSubstitution

/-!
# Transferring weighted L² majorants

Use the chart substitution estimate on the norm of the array.
Measurability of the majorant and finite norm suffice.

See `st:fd204-1:tensor-weights`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Weighted.TensorWeights

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω V : Region} {Y : X → X} {J₀ W₀ m : ℝ} {f : X → E}

theorem square (Ω : Region) (m : ℝ) (f : X → E) :
    eLpNorm (fun x => weight x ^ m • f x) 2 (vol Ω) ^ 2 =
      ∫⁻ x in (Ω : Set X), ENNReal.ofReal (weight x ^ (2*m) * ‖f x‖^2) := by
  rw [eLpNorm_two_sq]
  apply lintegral_congr
  intro x
  rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (weight_pos x).le _),mul_pow,
    two_mul,Real.rpow_add (weight_pos x),sq (weight x ^ m)]

structure Change (Ω V : Region) (Y : X → X) (J₀ W₀ : ℝ) : Prop where
  diff : DifferentiableOn ℝ Y Ω
  inj : InjOn Y Ω
  image : Y '' (Ω : Set X) = V
  det : 1 ≤ J₀
  weight_bound : 1 ≤ W₀
  jac : ∀ x ∈ Ω, |(fderiv ℝ Y x).det| ≤ J₀
  weights : ∀ x ∈ Ω, W₀⁻¹ * weight x ≤ weight (Y x) ∧ weight (Y x) ≤ W₀ * weight x

theorem Change.lift (h : Change Ω V Y J₀ W₀) (hm : m ∈ Icc (-1:ℝ) 1) {u : X → ℝ}
    (hu : MemLp u 2 (vol Ω)) (he : ∀ x ∈ Ω, weight x ^ m * ‖f (Y x)‖ ≤ u x) :
    eLpNorm (fun x => weight x ^ m • f x) 2 (vol V) < ⊤ := by
  have hh := weighted_substitution Ω.isOpen h.diff h.inj h.image h.det h.weight_bound
    h.jac h.weights hm f
  erw [← square V m f,← square Ω m (f ∘ Y)] at hh
  have hs : eLpNorm (fun x => weight x ^ m • (f ∘ Y) x) 2 (vol Ω) < ⊤ := by
    refine lt_of_le_of_lt (eLpNorm_mono_ae ?_) hu.2
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (weight_pos x).le _)]
    exact (he x hx).trans (le_abs_self _)
  have ht := hh.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.pow_lt_top_iff.mpr (Or.inl hs)))
  exact (ENNReal.pow_lt_top_iff.mp ht).resolve_right (by norm_num)

theorem Change.zero (h : Change Ω V Y J₀ W₀) {u : X → ℝ}
    (hu : MemLp u 2 (vol Ω)) (he : ∀ x ∈ Ω, ‖f (Y x)‖ ≤ u x) :
    eLpNorm f 2 (vol V) < ⊤ := by
  simpa only [Real.rpow_zero,one_smul] using h.lift (f := f) (m := 0)
    (by norm_num) hu (by simpa only [Real.rpow_zero,one_mul] using he)

theorem Change.one (h : Change Ω V Y J₀ W₀) {u : X → ℝ}
    (hu : MemLp u 2 (vol Ω)) (he : ∀ x ∈ Ω, weight x * ‖f (Y x)‖ ≤ u x) :
    eLpNorm (weight • f) 2 (vol V) < ⊤ := by
  simpa only [Real.rpow_one] using! h.lift (f := f) (m := 1)
    (by norm_num) hu (by simpa only [Real.rpow_one] using he)

theorem Change.neg_one (h : Change Ω V Y J₀ W₀) {u : X → ℝ}
    (hu : MemLp u 2 (vol Ω)) (he : ∀ x ∈ Ω, (weight x)⁻¹ * ‖f (Y x)‖ ≤ u x) :
    eLpNorm (fun x => (weight x)⁻¹ • f x) 2 (vol V) < ⊤ := by
  simpa only [Real.rpow_neg_one] using! h.lift (f := f) (m := -1)
    (by norm_num) hu (by simpa only [Real.rpow_neg_one] using he)

end Curvature.Weighted.TensorWeights
