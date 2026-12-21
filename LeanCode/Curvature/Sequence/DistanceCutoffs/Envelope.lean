import Curvature.Hilbert.Truncation.PositivePart
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth upper approximation with a prescribed slope bound

For `st:sequence:distance-cutoffs`, use one regularized cone per sample
point. Each smooth minimum stays above the function, retains the slope
bound by convexity, and preserves the earlier upper estimates. Thus
the error does not depend on the number of sample points.
-/

open Filter Metric Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Sequence.DistanceCutoffs

open Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H r δ : ℝ} {a b : E → ℝ}

private def rounded (r : ℝ) (c x : E) : ℝ := Real.sqrt (r^2 + ‖x-c‖^2)

private theorem rounded_smooth (hr : 0 < r) (c : E) :
    ContDiff ℝ ∞ (rounded r c) :=
  (contDiff_const.add ((contDiff_id.sub contDiff_const).norm_sq ℝ)).sqrt
    (fun _ => by dsimp; positivity)

private theorem rounded_bound (hr : 0 < r) (c x v : E) :
    |fderiv ℝ (rounded r c) x v| ≤ ‖v‖ := by
  have hd := (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const c).norm_sq.const_add (r^2)).sqrt
    (by dsimp; positivity)
  have he : fderiv ℝ (rounded r c) x = (1 / (2 * rounded r c x)) •
      (2 • (innerSL ℝ (x-c)).comp (ContinuousLinearMap.id ℝ E)) := hd.fderiv
  have hv : fderiv ℝ (rounded r c) x v = ⟪x-c,v⟫ / rounded r c x := by
    rw [he,smul_apply,smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      innerSL_apply_apply,smul_eq_mul,two_smul]
    ring
  have hp : 0 < rounded r c x := by unfold rounded; positivity
  have hl : ‖x-c‖ ≤ rounded r c x := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  rw [hv,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

private def lower (δ : ℝ) (a b : E → ℝ) (x : E) : ℝ :=
  a x - smoothPositivePart 0 δ (a x - b x)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem lower_value (hδ : 0 < δ) (a b : E → ℝ) (x : E) :
    min (a x) (b x) ≤ lower δ a b x ∧ lower δ a b x ≤ a x ∧ lower δ a b x ≤ b x + δ := by
  obtain ⟨h₁,h₂,h₃⟩ := smoothPositivePart.bounds hδ 0 (a x - b x)
  rw [sub_zero] at h₂ h₃
  unfold lower
  rcases le_total (a x) (b x) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)] at h₂ h₃
    rw [min_eq_left h]
    exact ⟨by linarith,by linarith,by linarith⟩
  · rw [max_eq_left (sub_nonneg.mpr h)] at h₂ h₃
    rw [min_eq_right h]
    exact ⟨by linarith,by linarith,by linarith⟩

private theorem lower_bound (δ : ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (x v : E) (h₁ : |fderiv ℝ a x v| ≤ H) (h₂ : |fderiv ℝ b x v| ≤ H) :
    |fderiv ℝ (lower δ a b) x v| ≤ H := by
  let k := deriv (smoothPositivePart 0 δ) (a x - b x)
  have hk : k ∈ Icc (0:ℝ) 1 := smoothPositivePart.deriv_range _ _ _
  have hd := (ha.differentiable (by simp) x).hasFDerivAt
  have he := (hb.differentiable (by simp) x).hasFDerivAt
  have hf : HasDerivAt (smoothPositivePart 0 δ) k ((a-b) x) := ((smoothPositivePart.smooth 0 δ).differentiable (by simp) (a x - b x)).hasDerivAt
  have hD : fderiv ℝ (lower δ a b) x =
      fderiv ℝ a x - k • (fderiv ℝ a x - fderiv ℝ b x) :=
    (hd.sub (hf.comp_hasFDerivAt (f := a-b) x (hd.sub he))).fderiv
  rw [hD,sub_apply,smul_apply,sub_apply,smul_eq_mul]
  have h₃ := abs_le.mp h₁
  have h₄ := abs_le.mp h₂
  exact abs_le.mpr ⟨by nlinarith [hk.1,hk.2],by nlinarith [hk.1,hk.2]⟩

theorem envelope {K V : Set E} {f : E → ℝ} (hK : IsCompact K) (hV : K ⊆ V)
    (hb : ∀ x ∈ V, f x ∈ Icc (0:ℝ) 1) (hH : 0 < H)
    (hl : ∀ x ∈ V, ∀ y ∈ V, |f x - f y| ≤ H * ‖x-y‖) (hδ : 0 < δ) :
    ∃ a : E → ℝ, ContDiff ℝ ∞ a ∧ (∀ x v, |fderiv ℝ a x v| ≤ H * ‖v‖) ∧
      (∀ x ∈ V, f x ≤ a x ∧ a x ≤ 1) ∧ (∀ x ∈ K, a x ≤ f x + 2*δ) := by
  let r := δ / (3*H)
  have hr : 0 < r := by unfold r; positivity
  have hr' : 3*H*r = δ := mul_div_cancel₀ _ (by positivity)
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun y : K => ball y.val r) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self hr⟩)
  have step (l : Finset K) :
      ∃ a : E → ℝ, ContDiff ℝ ∞ a ∧ (∀ x v, |fderiv ℝ a x v| ≤ H * ‖v‖) ∧
      (∀ x ∈ V, f x ≤ a x ∧ a x ≤ 1) ∧
      ∀ y ∈ l, ∀ x ∈ V, x ∈ ball y.val r → a x ≤ f x + 2*δ := by
    classical
    induction l using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 1,contDiff_const,fun x v => by simp; positivity,
        fun x hx => ⟨(hb x hx).2,le_rfl⟩,by simp⟩
    | @insert y l _ ih =>
      obtain ⟨a,ha,ha',ha'',hprev⟩ := ih
      let b := fun x => f y + H * rounded r y.val x
      have hbs : ContDiff ℝ ∞ b := contDiff_const.add (contDiff_const.mul (rounded_smooth hr _))
      have hbd (x v) : |fderiv ℝ b x v| ≤ H * ‖v‖ := by
        have hd := ((rounded_smooth hr y.val).differentiable (by simp) x).hasFDerivAt
        have he : fderiv ℝ b x = H • fderiv ℝ (rounded r y.val) x :=
          ((hd.const_mul H).const_add (f y)).fderiv
        rw [he,smul_apply,smul_eq_mul,abs_mul,abs_of_pos hH]
        exact mul_le_mul_of_nonneg_left (rounded_bound hr _ _ _) hH.le
      refine ⟨lower δ a b,ha.sub ((smoothPositivePart.smooth _ _).comp (ha.sub hbs)),
        fun x v => lower_bound δ ha hbs x v (ha' x v) (hbd x v),?_,?_⟩
      · intro x hx
        have hxy := (abs_le.mp (hl x hx y.val (hV y.property))).2
        have hle : ‖x-y.val‖ ≤ rounded r y.val x :=
          Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
        have hh : f x ≤ b x := by unfold b; nlinarith
        exact ⟨(le_min (ha'' x hx).1 hh).trans (lower_value hδ a b x).1,
          (lower_value hδ a b x).2.1.trans (ha'' x hx).2⟩
      · intro z hz x hx hx'
        rcases Finset.mem_insert.mp hz with rfl|hz
        · rw [mem_ball,dist_eq_norm] at hx'
          have hu : rounded r z.val x ≤ 2*r :=
            Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [norm_nonneg (x-z.val)]⟩
          apply (lower_value hδ a b x).2.2.trans
          have hxy := (abs_le.mp (hl x hx z.val (hV z.property))).1
          unfold b
          nlinarith
        · exact (lower_value hδ a b x).2.1.trans (hprev z hz x hx hx')
  obtain ⟨a,ha,hd,hb',hc⟩ := step s
  refine ⟨a,ha,hd,hb',fun x hx => ?_⟩
  obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hs hx)
  exact hc y hy x (hV hx) hy'

end Curvature.Sequence.DistanceCutoffs
