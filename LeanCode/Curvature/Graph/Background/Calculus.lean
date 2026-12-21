import Curvature.Graph.AmbientSmooth
import Curvature.Graph.SegmentTaylor
import Curvature.Sobolev.Operators
import Curvature.Geometry.LocalInverse
import Curvature.Measure.Substitution

/-!
# Calculus on graphs and intervals

Items (2), (3), (6), (7), (9), (27)–(30) of `st:graph-b:background`.
The smooth-coordinate Hessian rule is treated in WeakCoordinates.
The time-coordinate convention uses the affine time charts with
slopes of either sign.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold Ring
noncomputable section

namespace Curvature.Graph.Background

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x y : E} {C : ℝ} {D : Set E}

theorem mean_value (h : Convex ℝ D) {L : E → E →L[ℝ] F}
    (hd : ∀ z ∈ D, HasFDerivWithinAt f (L z) D z)
    (hb : ∀ z ∈ D, ‖L z‖ ≤ C) (hx : x ∈ D) (hy : y ∈ D) :
    ‖f y - f x‖ ≤ C * ‖y - x‖ :=
  h.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb hx hy

theorem segment_bound (ho : IsOpen D) (hs : segment ℝ x y ⊆ D)
    (hd : DifferentiableOn ℝ f D) (hb : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ f z‖ ≤ C) :
    ‖f y - f x‖ ≤ C * ‖y - x‖ :=
  mean_value (convex_segment x y) (fun _ hz =>
    (hd.differentiableAt (ho.mem_nhds (hs hz))).hasFDerivAt.hasFDerivWithinAt)
      hb (left_mem_segment _ _ _) (right_mem_segment _ _ _)

theorem neumann_half [CompleteSpace E] (K : E →L[ℝ] E) (hk : ‖K‖ ≤ 1/2) :
    IsUnit (1-K) ∧ HasSum (fun j : ℕ => K ^ j) (1-K)⁻¹ʳ ∧
      (1-K) * (1-K)⁻¹ʳ = 1 ∧ (1-K)⁻¹ʳ * (1-K) = 1 ∧ ‖(1-K)⁻¹ʳ‖ ≤ 2 := by
  have hh : ‖K‖ < 1 := hk.trans_lt (by norm_num)
  obtain ⟨hs,_,hl,hr,hb⟩ := Sobolev.neumann (-K) (by rwa [norm_neg])
  rw [norm_neg] at hb
  have he : (1 - ‖K‖)⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  simp only [← sub_eq_add_neg,neg_neg] at hs hl hr hb
  exact ⟨isUnit_one_sub_of_norm_lt_one hh,hs,hl,hr,hb.trans he⟩

theorem inverse [CompleteSpace E] (ho : IsOpen D) (hx : x ∈ D) (hf : ContDiffOn ℝ 1 f D)
    (hi : (fderiv ℝ f x).IsInvertible) : HasSmoothLocalInverse ℝ 1 f D x := by
  obtain ⟨L,hL⟩ := hi
  exact smoothLocalInverse ho hx hf le_rfl hL.symm

theorem substitution [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {P : E → E} {L : E → E →L[ℝ] E}
    (hD : MeasurableSet D) (hi : InjOn P D) (hd : ∀ x ∈ D, HasFDerivWithinAt P (L x) D x)
    (b : E → ℝ≥0∞) :
    (∫⁻ y in P '' D, b y ∂μ) = ∫⁻ x in D, ENNReal.ofReal |(L x).det| * b (P x) ∂μ :=
  lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hD hd hi b

theorem integral_norm {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (q : Z → E) :
    ‖∫ x, q x ∂μ‖ ≤ ∫ x, ‖q x‖ ∂μ := norm_integral_le_integral_norm q

theorem integral_map {Z : Type*} [MeasurableSpace Z] [CompleteSpace E] [CompleteSpace F]
    {μ : Measure Z} {q : Z → E} (hq : Integrable q μ) (L : E →L[ℝ] F) :
    (∫ x, L (q x) ∂μ) = L (∫ x, q x ∂μ) := L.integral_comp_comm hq

omit [NormedSpace ℝ E] in
theorem interval_integrable {a b : ℝ} {q : ℝ → E} (hab : a ≤ b) (hq : ContinuousOn q (Icc a b)) :
    IntervalIntegrable q volume a b := hq.intervalIntegrable_of_Icc hab

theorem supremum {S : Set ℝ} (hb : BddAbove S) :
    (∀ x ∈ S, x ≤ sSup S) ∧ (S.Nonempty → ∀ r < sSup S, ∃ x ∈ S, r < x) :=
  ⟨fun _ => le_csSup hb,fun hn _ => exists_lt_of_lt_csSup hn⟩

theorem within {f : ℝ → ℝ} {I : Set ℝ} {z : ℝ} :
    ContinuousWithinAt f I z ↔
      ∀ ε > 0, ∃ δ > 0, ∀ u ∈ I, |u-z| < δ → |f u - f z| < ε := by
  rw [Metric.continuousWithinAt_iff]
  simp only [Real.dist_eq]

theorem derivatives {f g : ℝ → ℝ} {z : ℝ} (he : f =ᶠ[𝓝 z] g) :
    deriv f z = deriv g z := he.deriv_eq

theorem interval_images {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    IsCompact (Icc a b) ∧ Icc (f a) (f b) ⊆ f '' Icc a b ∧ Icc (f b) (f a) ⊆ f '' Icc a b ∧
      ((∀ x ∈ Ioo a b, 0 < deriv f x) → StrictMonoOn f (Icc a b)) := by
  refine ⟨isCompact_Icc,intermediate_value_Icc hab hf,intermediate_value_Icc' hab hf,fun hd =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hf ?_⟩
  rwa [interior_Icc]

section Manifolds

variable {G H H' H'' M N P : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    [ChartedSpace H M] [ChartedSpace H' N] [ChartedSpace H'' P]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} {L : ModelWithCorners ℝ G H''}

theorem smooth_composition {u : M → N} {v : N → P}
    (hv : ContMDiff J L ∞ v) (hu : ContMDiff I J ∞ u) :
    ContMDiff I L ∞ (v ∘ u) := hv.comp hu

end Manifolds
end Curvature.Graph.Background
