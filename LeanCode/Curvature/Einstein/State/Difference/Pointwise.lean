import Curvature.Einstein.State.Difference.Source
import Curvature.Einstein.State.Composition.Superposition

/-!
# Pointwise coefficient difference bounds

For `st:fd029-3:iteration-bounds`, take uniform segment estimates
using the smooth extensions on the entire space of symmetric entries.
Change the two state slots separately before changing the metric.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Einstein.Iteration.Difference

open Reduction (E State A₀ B region)

structure Bounds (L : Region) (M : ℝ) : Prop where
  one : 1 ≤ M
  a : ∀ z ∈ region L, ‖A₀ z‖ ≤ M
  b : ∀ z ∈ region L, ‖B z‖ ≤ M
  db : ∀ x ∈ region L, ∀ y ∈ region L, ‖B x - B y‖ ≤ M * ‖x-y‖
  dp : ∀ j, ∀ x ∈ region L, ∀ y ∈ region L, ‖Reduction.P x j - Reduction.P y j‖ ≤ M * ‖x-y‖

variable {L : Region} {M : ℝ}

private theorem increment {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (h : Reduction.Extension (region L) f) :
    ∃ C : ℝ, ∀ x ∈ region L, ∀ y ∈ region L, ‖f x - f y‖ ≤ C * ‖x-y‖ := by
  obtain ⟨g,hg,hc,he,_⟩ := h
  obtain ⟨C,_,hb⟩ := Superposition.increment hg hc
  refine ⟨C, fun x hx y hy => ?_⟩
  rw [← he.self_of_nhdsSet hx,← he.self_of_nhdsSet hy]
  exact hb y x

private theorem bounded {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Region) {f : E → F} (h : ContDiffOn ℝ ∞ f Reduction.domain) :
    ∃ C : ℝ, ∀ z ∈ region L, ‖f z‖ ≤ C :=
  (Reduction.region_compact L).exists_bound_of_continuousOn
    (h.continuousOn.mono (Reduction.region_subset L))

theorem bounds (L : Region) : ∃ M, Bounds L M := by
  obtain ⟨a,ha⟩ := bounded L Reduction.A₀_smooth
  obtain ⟨b,hb⟩ := bounded L Reduction.B_smooth
  obtain ⟨c,hc⟩ := increment (Reduction.extensions L).2.2.2
  choose d hd using fun j => increment ((Reduction.extensions L).2.2.1 j)
  obtain ⟨e,he⟩ := (finite_range d).bddAbove
  let m := max 1 (max a (max b (max c e)))
  have ha' : a ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hb' : b ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hd' : max c e ≤ m :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨m,le_max_left _ _,fun x hx => (ha x hx).trans ha',
    fun x hx => (hb x hx).trans hb',fun x hx y hy => ?_,fun j x hx y hy => ?_⟩
  · exact (hc x hx y hy).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hd') (norm_nonneg _))
  · exact (hd j x hx y hy).trans
      (mul_le_mul_of_nonneg_right ((he (mem_range_self j)).trans
        ((le_max_right _ _).trans hd')) (norm_nonneg _))

def majorant (x y : E) (u v : State) (D : Fin 3 → State) : ℝ :=
  (‖u‖ + ‖v‖) * ‖u-v‖ + ‖x-y‖ * (‖v‖ * ‖v‖ + ∑ j, ‖D j‖)

theorem majorant_nonneg (x y : E) (u v : State) (D : Fin 3 → State) :
    0 ≤ majorant x y u v D := by unfold majorant; positivity

namespace Bounds

variable (h : Bounds L M) {x y : E} (hx : x ∈ region L) (hy : y ∈ region L)
include h hx hy

theorem quadratic (u v : State) :
    ‖B x u u - B y v v‖ ≤
      M * ((‖u‖ + ‖v‖) * ‖u-v‖ + ‖x-y‖ * (‖v‖ * ‖v‖)) := by
  have he : B x u u - B y v v = B x u (u-v) + B x (u-v) v + (B x - B y) v v := by
    rw [map_sub,map_sub (B x),sub_apply,sub_apply,sub_apply]
    abel
  have hb (s t : State) : ‖B x s t‖ ≤ M * ‖s‖ * ‖t‖ :=
    (B x s).le_of_opNorm_le ((B x).le_of_opNorm_le (h.b x hx) s) t
  have hc : ‖(B x - B y) v v‖ ≤ M * ‖x-y‖ * ‖v‖ * ‖v‖ :=
    ((B x - B y) v).le_of_opNorm_le
      ((B x - B y).le_of_opNorm_le (h.db x hx y hy) v) v
  rw [he]
  refine (norm_add_le _ _).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add (hb _ _) (hb _ _))) hc).trans_eq ?_)
  ring

theorem pointwise (u v : State) (D : Fin 3 → State) :
    ‖B x u u - B y v v - ∑ j, (Reduction.P x j - Reduction.P y j) (D j)‖ ≤ M * majorant x y u v D := by
  have hp : ‖∑ j, (Reduction.P x j - Reduction.P y j) (D j)‖ ≤ M * ‖x-y‖ * ∑ j, ‖D j‖ := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
      (Reduction.P x j - Reduction.P y j).le_of_opNorm_le (h.dp j x hx y hy) _)
  refine (norm_sub_le _ _).trans ((add_le_add (h.quadratic hx hy u v) hp).trans_eq ?_)
  unfold majorant
  ring

end Bounds
end Curvature.Einstein.Iteration.Difference
