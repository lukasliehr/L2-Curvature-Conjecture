import Curvature.Geometry.Background.Calculus
import Curvature.Analysis.ConvexPrimitive
import Curvature.Analysis.MatrixEstimates
import Curvature.Einstein.Matrix
import Curvature.Weighted.WeakCalculus.Integration
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Calculus for the harmonic-radius argument

Part 3, `st:harmonic-a:bg-calculus`. For the derivative of an interval
integral, compactness is needed only in the integration variable. The
parameter space may be infinite-dimensional.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

namespace Curvature.HarmonicBackground

variable {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem bilinear (B : E →L[ℝ] F →L[ℝ] G) {f : H → E} {g : H → F}
    {x : H} {L : H →L[ℝ] E} {M : H →L[ℝ] F}
    (hf : HasFDerivAt f L x) (hg : HasFDerivAt g M x) :
    ∃ D : H →L[ℝ] G, HasFDerivAt (fun y => B (f y) (g y)) D x ∧
      ∀ v, D v = B (L v) (g x) + B (f x) (M v) :=
  ⟨_,B.hasFDerivAt_of_bilinear hf hg,fun _ => add_comm _ _⟩

open scoped Matrix.Norms.Frobenius Ring in
/-- The Frobenius norm is a complete normed-ring norm, so its derivative
formula follows directly. The corresponding Euclidean operator norm
formula is `Einstein.matrix_inverse_differential`. -/
theorem inverse_frobenius {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) :
    ContDiffAt ℝ ∞ (fun B : Matrix ι ι ℝ => B⁻¹) A ∧
    ∀ K, fderiv ℝ (fun B : Matrix ι ι ℝ => B⁻¹) A K = -A⁻¹ * K * A⁻¹ := by
  obtain ⟨u, rfl⟩ := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hA)
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  refine ⟨contDiffAt_ringInverse ℝ u, fun K => ?_⟩
  have he := DFunLike.congr_fun (fderiv_inverse (𝕜 := ℝ) u) K
  simpa only [neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    Ring.inverse_unit, neg_mul] using! he

theorem interval_fundamental [CompleteSpace E] {a b : ℝ} {f g : ℝ → E}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t) (hg : IntervalIntegrable g volume a b) :
    (∫ t in a..b, g t) = f b - f a ∧ (∫ t in b..a, g t) = f a - f b := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf hd hg
  exact ⟨he,by rw [intervalIntegral.integral_symm,he,neg_sub]⟩

theorem interval_continuous [CompleteSpace E] {a b : ℝ} {f g : ℝ → E}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t) (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable g volume a b ∧ (∫ t in a..b, g t) = f b - f a := by
  have hi : IntervalIntegrable g volume a b :=
    (show ContinuousOn g (uIcc a b) by rwa [uIcc_of_le hab]).intervalIntegrable
  exact ⟨hi,(interval_fundamental hab hf hd hi).1⟩

theorem interval_norm (f : ℝ → E) {a b : ℝ} (hab : a ≤ b) :
    ‖∫ t in a..b, f t‖ ≤ ∫ t in a..b, ‖f t‖ :=
  intervalIntegral.norm_integral_le_integral_norm hab

theorem one_sub_exp (t : ℝ) : 1 - t ≤ Real.exp (-t) := Real.one_sub_le_exp_neg t

section Parameter

variable {U : Set H} {x₀ : H} {a b : ℝ}

omit [NormedSpace ℝ H] [NormedSpace ℝ E] in
theorem section_continuous {F : H → ℝ → E}
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ Icc a b)) (hx : x₀ ∈ U) :
    ContinuousOn (F x₀) (Icc a b) :=
  hF.comp (f := fun t => (x₀,t)) (continuous_const.prodMk continuous_id).continuousOn
    (fun _ ht => ⟨hx,ht⟩)

omit [NormedSpace ℝ H] [NormedSpace ℝ E] in
/-- A compact time section and continuity on the relative product
give a single parameter neighbourhood with a uniform bound. -/
theorem tube_bound {F : H → ℝ → E}
    (ho : IsOpen U) (hx : x₀ ∈ U)
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ Icc a b)) :
    ∃ W ∈ 𝓝 x₀, W ⊆ U ∧ ∃ C : ℝ, ∀ x ∈ W, ∀ t ∈ Icc a b, ‖F x t‖ ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (section_continuous hF hx)
  let A := Iio (C+1)
  have htube : (fun p : H × ℝ => ‖F p.1 p.2‖) ⁻¹' A ∈
      𝓝ˢ[U ×ˢ Icc a b] ({x₀} ×ˢ Icc a b) := by
    have hA : A ∈ 𝓝ˢ A := isOpen_Iio.mem_nhdsSet.mpr (Subset.refl _)
    refine nhdsSetWithin_mono_left ?_
      (hF.norm.preimage_mem_nhdsSetWithin_of_mem_nhdsSet hA)
    rintro ⟨x,t⟩ ⟨(rfl : x = x₀),ht⟩
    exact ⟨⟨hx,ht⟩,lt_of_le_of_lt (hC t ht) (lt_add_one _)⟩
  obtain ⟨W,hw,hh⟩ := generalized_tube_lemma_left isCompact_singleton isCompact_Icc htube
  rw [nhdsSetWithin_singleton,nhdsWithin_eq_nhds.mpr (ho.mem_nhds hx)] at hw
  exact ⟨W ∩ U,inter_mem hw (ho.mem_nhds hx),inter_subset_right,C+1,
    fun x hx' t ht => le_of_lt (hh (a := (x,t)) ⟨hx'.1,ht⟩)⟩

theorem interval_parameter {F : H → ℝ → E} {D : H → ℝ → H →L[ℝ] E}
    (ho : IsOpen U) (hx : x₀ ∈ U) (hab : a ≤ b)
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ Icc a b))
    (hd : ∀ x ∈ U, ∀ t ∈ Icc a b, HasFDerivAt (fun y => F y t) (D x t) x)
    (hD : ContinuousOn (Function.uncurry D) (U ×ˢ Icc a b)) :
    HasFDerivAt (fun x => ∫ t in a..b, F x t) (∫ t in a..b, D x₀ t) x₀ := by
  obtain ⟨W,hw,hU,C,hC⟩ := tube_bound ho hx hD
  have hs : uIoc a b ⊆ Icc a b := by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun _ => C) hw ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [ho.mem_nhds hx] with x hx'
    exact ((section_continuous hF hx').mono hs).aestronglyMeasurable measurableSet_uIoc
  · exact (show ContinuousOn (F x₀) (uIcc a b) by
      rw [uIcc_of_le hab]; exact section_continuous hF hx).intervalIntegrable
  · exact ((section_continuous hD hx).mono hs).aestronglyMeasurable measurableSet_uIoc
  · exact .of_forall fun t ht x hx' => hC x hx' t (hs ht)
  · exact .of_forall fun t ht x hx' => hd x (hU hx') t (hs ht)

end Parameter

end Curvature.HarmonicBackground
