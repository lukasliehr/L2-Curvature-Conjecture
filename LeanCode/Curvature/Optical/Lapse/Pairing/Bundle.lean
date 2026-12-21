import Curvature.Sequence.Bundle.Components.Connection
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Metric differentiation for sections in charts and at caps

Lemma 75.5 (`st:xb-109:metric-pairings`). Extend fibre values to
smooth local sections to test the compatibility tensor. Once this
tensor vanishes the formula applies to every differentiable section
and the curve identities hold for within-derivatives as well.
-/

open Filter Module Set IsManifold Manifold Bundle FiberBundle
open scoped ContDiff Manifold Topology RealInnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Lapse

variable {E H M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {V : M → Type*} [TopologicalSpace (TotalSpace A V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle A V] [VectorBundle ℝ A V] [ContMDiffVectorBundle ∞ A V I]
    [IsContMDiffRiemannianBundle I ∞ A V]
    {D : CovariantDerivative I A V}
local notation "B" => I.prod 𝓘(ℝ,A)
local notation "R" => 𝓘(ℝ,ℝ)

/-- Only smooth local test sections are needed in the hypothesis. -/
theorem metric_of_smooth (h : ∀ O : Set M, IsOpen O →
    ∀ U W : ∀ x, V x, ContMDiffOn I B ∞ (T% U) O → ContMDiffOn I B ∞ (T% W) O →
    ∀ p ∈ O, ∀ v : TangentSpace I p, mvfderiv I (fun x => inner ℝ (U x) (W x)) p v =
      inner ℝ (D U p v) (W p) + inner ℝ (U p) (D W p v)) : D.IsMetricCompatible := by
  unfold CovariantDerivative.IsMetricCompatible
  funext p
  ext u w v
  obtain ⟨U,hu,hU⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I A u
  obtain ⟨W,hw,hW⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I A w
  obtain ⟨O,hsub,ho,hp⟩ := mem_nhds_iff.mp (inter_mem hu hw)
  have he := h O ho (FiberBundle.extend A u) (FiberBundle.extend A w)
    (hU.mono (fun _ hx => (hsub hx).1)) (hW.mono (fun _ hx => (hsub hx).2)) p hp v
  simp only [FiberBundle.extend_apply_self] at he
  rw [CovariantDerivative.derivMetricTensor_apply_eq_extend,he,add_sub_cancel_left,sub_self]
  rfl

variable {U W : ∀ x, V x} {p : M}

theorem metric_pairing (hD : D.IsMetricCompatible) (hu : MDifferentiableAt I B (T% U) p)
    (hw : MDifferentiableAt I B (T% W) p) (v : TangentSpace I p) :
    mvfderiv I (fun x => inner ℝ (U x) (W x)) p v =
      inner ℝ (D U p v) (W p) + inner ℝ (U p) (D W p v) :=
  hD.mvfderiv_inner_eq (σ := U) (τ := W) (x := p) (fun _ => v) hu hw

theorem length_derivative (hD : D.IsMetricCompatible) (hu : MDifferentiableAt I B (T% U) p)
    (v : TangentSpace I p) :
    mvfderiv I (fun x => ‖U x‖^2) p v = 2 * inner ℝ (D U p v) (U p) := by
  have h := metric_pairing hD hu hu v
  simpa only [real_inner_self_eq_norm_sq,real_inner_comm (U p) (D U p v),two_mul] using h

theorem regularized (hD : D.IsMetricCompatible) (hu : MDifferentiableAt I B (T% U) p)
    {ε : ℝ} (hε : 0 < ε) (v : TangentSpace I p) :
    let a := √(‖U p‖^2+ε^2)
    let d := mvfderiv I (fun x => √(‖U x‖^2+ε^2)) p v
    d = inner ℝ (D U p v) (U p) / a ∧
    |d| ≤ ‖U p‖ / a * ‖D U p v‖ ∧ ‖U p‖ / a * ‖D U p v‖ ≤ ‖D U p v‖ := by
  intro a d
  let f := fun x => ‖U x‖^2
  have hf : MDifferentiableAt I R f p := by
    simpa only [real_inner_self_eq_norm_sq] using hu.inner_bundle hu
  let φ := fun t : ℝ => √(t+ε^2)
  have hφ : HasDerivAt φ (1/(2*a)) (f p) := by
    have H := ((hasDerivAt_id' (f p)).add_const (ε^2)).sqrt
      (show f p + ε^2 ≠ 0 by unfold f; positivity)
    simpa only [one_mul,mul_one] using H
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have he : d = inner ℝ (D U p v) (U p) / a := by
    have H := mfderiv_comp_apply p hφ.differentiableAt.mdifferentiableAt hf v
    rw [mfderiv_eq_fderiv] at H
    refine H.trans ?_
    change fderiv ℝ φ (f p) (mvfderiv I (fun x => ‖U x‖^2) p v) = _
    rw [fderiv_eq_deriv_mul,hφ.deriv,length_derivative hD hu]
    field_simp
  refine ⟨he,?_,?_⟩
  · rw [he,abs_div,abs_of_pos ha,div_mul_eq_mul_div,mul_comm ‖U p‖]
    exact div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) ha.le
  · exact mul_le_of_le_one_left (norm_nonneg _)
      ((div_le_one ha).mpr (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))))

theorem pairing_curve (hD : D.IsMetricCompatible) {c : ℝ → M} {s : ℝ} {J : Set ℝ}
    (hc : MDifferentiableWithinAt R I c J s)
    (hu : MDifferentiableAt I B (T% U) (c s)) (hw : MDifferentiableAt I B (T% W) (c s)) :
    let v := mfderivWithin R I c J s (1:ℝ)
    HasDerivWithinAt (fun r => inner ℝ (U (c r)) (W (c r)))
      (inner ℝ (D U (c s) v) (W (c s)) + inner ℝ (U (c s)) (D W (c s) v)) J s := by
  intro v
  rw [← metric_pairing hD hu hw v]
  have hd : MDifferentiableAt I R (fun x => inner ℝ (U x) (W x)) (c s) :=
    MDifferentiableAt.inner_bundle (b := id) (v := U) (w := W) hu hw
  have he := hd.hasMFDerivAt.comp_hasMFDerivWithinAt s hc.hasMFDerivWithinAt
  have H : HasFDerivWithinAt (fun r => inner ℝ (U (c r)) (W (c r)))
      ((mvfderiv I (fun x => inner ℝ (U x) (W x)) (c s)).comp
        (mfderivWithin R I c J s) : ℝ →L[ℝ] ℝ) J s :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp he
  exact H.hasDerivWithinAt

theorem regularized_curve (hD : D.IsMetricCompatible) {c : ℝ → M} {s : ℝ} {J : Set ℝ}
    (hc : MDifferentiableWithinAt R I c J s)
    (hu : MDifferentiableAt I B (T% U) (c s)) {ε : ℝ} (hε : 0 < ε) :
    let v := mfderivWithin R I c J s (1:ℝ)
    HasDerivWithinAt (fun r => √(‖U (c r)‖^2+ε^2))
      (inner ℝ (D U (c s) v) (U (c s)) / √(‖U (c s)‖^2+ε^2)) J s := by
  intro v
  have hh : HasDerivWithinAt (fun r => ‖U (c r)‖^2)
      (2 * inner ℝ (D U (c s) v) (U (c s))) J s := by
    dsimp only [v]
    simpa only [real_inner_self_eq_norm_sq,
      real_inner_comm (U (c s)) (D U (c s) (mfderivWithin R I c J s (1:ℝ))),two_mul]
      using pairing_curve hD hc hu hu
  have hd := (hh.add_const (ε^2)).sqrt (by positivity)
  rwa [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at hd

end Curvature.Optical.Lapse
