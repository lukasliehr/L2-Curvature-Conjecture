import Curvature.Optical.Bootstrap.Blocks.Continuity.Coefficients

/-!
# Continuity of the form with one fixed argument

For `st:fd112-2:blocks` use the equivalence of the order-one spaces
with the same constant on every leaf. The compact test coefficients
control the full dual norm by density of the second argument. The
first argument can then be approximated uniformly in the parameter.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.MovingForm

open Sharp.Frame (Leaf ListSpace orderOne orderOne_nonneg)
open Sharp.Frame.Leaf (Test)
open scoped Sharp.Frame.Leaf
open Heat.Parameter (Joint)
open Sobolev (Hs)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {I : Type*} [TopologicalSpace I] {K : ℝ} {r : ℕ} (P : Leaf K)

abbrev Dual (r : ℕ) := Domain r →L[ℝ] ℝ

section Pullback
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (T : E ≃L[ℝ] V) {C : ℝ}

def pull : V →L[ℝ] V →L[ℝ] ℝ :=
  (((innerSL ℝ).comp T.symm.toContinuousLinearMap).flip.comp T.symm.toContinuousLinearMap).flip

theorem pull_apply (z v : V) : pull T z v = ⟪T.symm z,T.symm v⟫_ℝ := rfl

theorem pull_test (x y : E) : pull T (T x) (T y) = ⟪x,y⟫_ℝ := by
  rw [pull_apply,T.symm_apply_apply,T.symm_apply_apply]

theorem pull_bound (hC : 0 ≤ C) (h : ∀ v, ‖T.symm v‖ ≤ C * ‖v‖) (z : V) :
    ‖pull T z‖ ≤ C ^ 2 * ‖z‖ := by
  refine (pull T z).opNorm_le_bound (by positivity) fun v => ?_
  rw [pull_apply,Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (h z)
    (h v) (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).trans_eq (by ring))

theorem pull_coercive (h : ∀ w, ‖T w‖ ≤ C * ‖w‖) (z : V) :
    ‖z‖ ≤ C ^ 2 * ‖pull T z‖ := by
  by_cases hz : z = 0
  · rw [hz,norm_zero]
    positivity
  have hh := h (T.symm z)
  rw [T.apply_symm_apply] at hh
  have he : ‖T.symm z‖ ^ 2 ≤ ‖pull T z‖ * ‖z‖ := by
    rw [← real_inner_self_eq_norm_sq,← pull_apply]
    exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact (pull T z).le_opNorm _)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  rw [← sq,mul_assoc]
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

end Pullback

def form (r : ℕ) : Domain r →L[ℝ] Dual r := pull (P.read₁ r)

theorem form_apply (z v : Domain r) :
    form P r z v = ⟪(P.read₁ r).symm z,(P.read₁ r).symm v⟫_ℝ := rfl

theorem form_bound (z : Domain r) : ‖form P r z‖ ≤ orderOne K r ^ 2 * ‖z‖ :=
  pull_bound (P.read₁ r) (orderOne_nonneg K r) (P.unread₁_bound r) z

theorem coercive (z : Domain r) : ‖z‖ ≤ orderOne K r ^ 2 * ‖form P r z‖ :=
  pull_coercive (P.read₁ r) (P.read₁_bound r) z

theorem euclidean_eq (Q : Leaf K) (f : Test r) : P.euclidean f = Q.euclidean f := by
  apply Hs.realPhysical_injective zero_le_one
  exact Lp.ext ((P.euclidean_ae f).trans (Q.euclidean_ae f).symm)

theorem form_test (Q : Leaf K) (f g : Test r) :
    form P r (Q.euclidean f) (Q.euclidean g) = ⟪P.lift f,P.lift g⟫_ℝ := by
  have he (v : Test r) : Q.euclidean v = P.read₁ r (P.lift v) :=
    (euclidean_eq Q P v).trans (P.read₁_lift r v).symm
  exact (congrArg₂ (fun x y => form P r x y) (he f) (he g)).trans
    (pull_test (P.read₁ r) (P.lift f) (P.lift g))

include P in
theorem dual_bound (d : Dual r) {B : ℝ} (hb : 0 ≤ B)
    (hh : ∀ g : Test r, ‖d (P.euclidean g)‖ ≤ B * ‖P.euclidean g‖) : ‖d‖ ≤ B := by
  refine d.opNorm_le_bound hb fun v => ?_
  obtain ⟨g,hg⟩ := P.euclidean_dense v
  exact le_of_tendsto_of_tendsto ((d.continuous.tendsto v).comp hg).norm
    (hg.norm.const_mul B) (.of_forall fun n => hh (g n))

variable {L : I → Leaf K} (h : Joint (K := fun _ => K) (M := fun _ => ENNReal.ofReal K) L)

theorem test_difference (f : Test r) (s t : I) :
    ‖form (L s) r (P.euclidean f) - form (L t) r (P.euclidean f)‖ ≤
      ‖coefficient h f s - coefficient h f t‖ := by
  refine dual_bound P _ (norm_nonneg _) fun g => ?_
  rw [sub_apply,form_test,form_test,coefficient_pair h f g s,coefficient_pair h f g t,
    ← inner_sub_left,Real.norm_eq_abs,← jet_norm g (P.euclidean_ae g)]
  exact abs_real_inner_le_norm _ _

theorem continuous_of_bound {A : Type*} [NormedAddCommGroup A] {u : I → A}
    {B : I → I → ℝ} (hc : ∀ t, Continuous (B t)) (hz : ∀ t, B t t = 0)
    (hb : ∀ t s, ‖u s - u t‖ ≤ B t s) : Continuous u := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hi := (hc t).tendsto t
  rw [hz] at hi
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (hb t) hi)

include h in
theorem test_path (f : Test r) : Continuous (fun t => form (L t) r (P.euclidean f)) :=
  continuous_of_bound (u := fun t => form (L t) r (P.euclidean f)) (B := fun t s => ‖coefficient h f s - coefficient h f t‖)
    (fun t => ((coefficient_continuous h f).sub continuous_const).norm)
    (fun t => by rw [sub_self,norm_zero]) (fun t s => test_difference P h f s t)

include h in
theorem form_path (z : Domain r) : Continuous (fun t => form (L t) r z) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨f,hf⟩ := (L t).euclidean_dense z
  have hl := (hf.const_sub z).norm.const_mul (orderOne K r ^ 2)
  rw [sub_self,norm_zero,mul_zero] at hl
  refine (continuous_limit (u := fun s => form (L s) r z)
    (fun n => test_path (L t) h (f n)) hl ?_).continuousAt
  intro n s
  rw [← map_sub]
  exact form_bound (L s) _

end Curvature.Optical.Massive.MovingForm
