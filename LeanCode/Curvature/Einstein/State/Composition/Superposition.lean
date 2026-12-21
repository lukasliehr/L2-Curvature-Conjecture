import Curvature.Einstein.State.Composition.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth postcomposition in the supremum norm

For a compactly supported smooth map the quadratic remainder is
uniform over the entire input range. Pointwise evaluation of the
differential therefore gives the Fréchet differential on bounded
continuous functions. Iteration applies the same argument to the
successive differentials.

See `st:fd029-3:jet-products`.
-/

open Filter MeasureTheory Module Set Metric
open scoped BoundedContinuousFunction ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Iteration

namespace Superposition

universe u v

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

section General

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : V → W} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)

def post (u : Domain →ᵇ V) : Domain →ᵇ W :=
  let H := hc.exists_bound_of_continuous hf.continuous
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => f (u x))
    (hf.continuous.comp u.continuous) H.choose fun x => H.choose_spec (u x)

@[simp] theorem post_apply (u : Domain →ᵇ V) (x : Domain) :
    post hf hc u x = f (u x) := rfl

theorem smooth_derivative (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fderiv ℝ f) :=
  hf.fderiv_right (by simp)

include hf hc

theorem increment :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  obtain ⟨B,hB⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (smooth_derivative hf).continuous
  refine ⟨max B 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x y => ?_⟩
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by simp) z)
    (fun z _ => (hB z).trans (le_max_left _ _)) (mem_univ x) (mem_univ y)

theorem remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ x v, ‖f (x + v) - f x - fderiv ℝ f x v‖ ≤ C * ‖v‖ * ‖v‖ := by
  obtain ⟨C,hC,H⟩ := increment (smooth_derivative hf) (hc.fderiv ℝ)
  refine ⟨C,hC,fun x v => ?_⟩
  have he : x + v ∈ closedBall x ‖v‖ := by simp [mem_closedBall,dist_eq_norm]
  have hb (z : V) (hz : z ∈ closedBall x ‖v‖) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ C * ‖v‖ := by
    rw [mem_closedBall,dist_eq_norm] at hz
    exact (H x z).trans (mul_le_mul_of_nonneg_left hz hC.le)
  simpa only [add_sub_cancel_left] using
    (convex_closedBall x ‖v‖).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => hf.differentiable (by simp) z) hb
      (mem_closedBall_self (norm_nonneg _)) he

theorem hasFDeriv (u : Domain →ᵇ V) :
    HasFDerivAt (post hf hc)
      (applyBC V W (post (smooth_derivative hf) (hc.fderiv ℝ) u)) u := by
  obtain ⟨C,hC,H⟩ := remainder hf hc
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [ball_mem_nhds (0 : Domain →ᵇ V) (div_pos hε hC)] with v hv
  have hv' : C * ‖v‖ ≤ ε := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hC).mp (by simpa [mem_ball] using hv)).le
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro x
  exact (H (u x) (v x)).trans (mul_le_mul
    ((mul_le_mul_of_nonneg_left (v.norm_coe_le_norm x) hC.le).trans hv')
    (v.norm_coe_le_norm x) (norm_nonneg _) hε.le)

theorem fderiv_post :
    fderiv ℝ (post hf hc) =
      (applyBC V W) ∘ post (smooth_derivative hf) (hc.fderiv ℝ) :=
  funext fun u => (hasFDeriv hf hc u).fderiv

end General

private theorem finite (n : ℕ) {W : Type (max u v)} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : V → W} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ n (post hf hc) := by
  induction n generalizing W with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (show Differentiable ℝ (post hf hc) from
      fun u => (hasFDeriv hf hc u).differentiableAt).continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv,fderiv_post]
    exact ⟨fun u => (hasFDeriv hf hc u).differentiableAt,by simp,
      (applyBC V W).contDiff.comp (ih (smooth_derivative hf) (hc.fderiv ℝ))⟩

theorem smooth {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : V → W} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (post hf hc) := by
  have hd : ContDiff ℝ ∞ (post (smooth_derivative hf) (hc.fderiv ℝ)) :=
    contDiff_infty.mpr (fun n => finite n (smooth_derivative hf) (hc.fderiv ℝ))
  rw [contDiff_infty_iff_fderiv,fderiv_post]
  exact ⟨fun u => (hasFDeriv hf hc u).differentiableAt,(applyBC V W).contDiff.comp hd⟩

end Superposition

theorem BCPath.smooth_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {I : Set ℝ} {k : ℕ∞} {u : Field V}
    (hu : BCPath I k u) {f : V → W} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    BCPath I k (fun t x => f (u t x)) := by
  obtain ⟨U,hU,H⟩ := hu
  refine ⟨_,(Superposition.smooth hf hc).of_le ?_ |>.comp_contDiffOn hU,fun t ht => ?_⟩
  · exact WithTop.coe_le_coe.mpr le_top
  · funext x
    exact congrArg f (congrFun (H t ht) x)

end Curvature.Einstein.Iteration
