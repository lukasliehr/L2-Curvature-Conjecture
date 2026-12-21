import Curvature.Parabolic.Continuation.GraphEquation
import Curvature.Parabolic.Continuation.ForcingFive.Expansion.Basic
import Curvature.Parabolic.Continuation.Threshold

/-!
# Scalar coefficients in the fifth-order expansion

For `st:strip:forcing-five` we retain all four ordered matrix
entries. The general estimate may depend on the sixth-order
data budget. At weight six the undifferentiated matrix instead
has a small bound independent of this budget.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Topology Real
noncomputable section

namespace Curvature.Parabolic.Continuation.ForcingFive

open Expansion (Family Label Letter)
open Graph (Plane Field size deviation)
open Graph.Coefficient (Allowed Source cost direction directional_post)
open Sobolev (directional axis)

def pick (i : Label) : (RicciCoordinates.Mat 2 × ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun u := i.elim u.2 fun j => u.1 j.1 j.2
    map_add' u v := by cases i <;> rfl
    map_smul' c u := by cases i <;> rfl }

def fields (g k : Field) : Family := fun i => pick i ∘ coefficients g k

theorem entry_le (A : RicciCoordinates.Mat 2) (i j : Fin 2) : |A i j| ≤ ‖A‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,frobenius_norm_sq]
  exact (Finset.single_le_sum (f := fun b => (A i b)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, (A a b)^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem pick_le (i : Label) (u : RicciCoordinates.Mat 2 × ℝ) : |pick i u| ≤ ‖u.1‖ + |u.2| := by
  cases i with
  | none => exact le_add_of_nonneg_left (norm_nonneg _)
  | some ij =>
    exact (entry_le u.1 ij.1 ij.2).trans (le_add_of_nonneg_right (abs_nonneg _))

theorem allowed (i : Letter) : Allowed i.dir := by
  cases i with
  | y i => exact Graph.Coefficient.allowed_plane i
  | z => exact Graph.Coefficient.allowed_height 0
  | p i => exact Graph.Coefficient.allowed_height i.succ

variable {R lo hi e M : ℝ} {g k : Field} (h : Data R lo hi g k)
include h

theorem fields_smooth (i : Label) : ContDiff ℝ ∞ (fields g k i) :=
  (pick i).contDiff.comp (coefficients_smooth h)

theorem general_bound (hg : deviation g ≤ 1/4) (hm : size 6 g k ≤ M)
    (i : Label) {l : List Letter} (hl : l.length ≤ 5)
    (s : ℝ) (x : Plane) (z : ℝ) {p : Plane} (hp : ‖p‖ ≤ 1) :
    |directional (l.map Letter.dir) (fields g k i) (pack s x z p)| ≤ cost 5 1 M := by
  have he : directional (l.map Letter.dir) (fields g k i) =
      pick i ∘ directional (l.map Letter.dir) (coefficients g k) :=
    directional_post (pick i) (coefficients_smooth h) _
  rw [he,Function.comp_apply]
  refine (pick_le _ _).trans ((coefficients_bound h hg ?_ (by simpa using hl)
    (by rwa [packed_slope])).trans ?_)
  · intro v hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    exact allowed j
  · exact Graph.Coefficient.cost_mono _ zero_le_one (Graph.size_nonneg _ _ _) le_rfl hm

theorem matrix_small (hg : deviation g ≤ e) (he : e ≤ 1/10)
    (i : Fin 2 × Fin 2) (s : ℝ) (x : Plane) (z : ℝ) {p : Plane} (hp : ‖p‖ ≤ e) :
    |fields g k (some i) (pack s x z p)| ≤ 3 * e := by
  rw [fields,Function.comp_apply,packed_coefficients]
  refine (entry_le (A₀ g s x z p) i.1 i.2).trans ?_
  have hn := (norm_nonneg _).trans hp
  exact (Graph.inverse_bounds (h.toData.metric_symm (Graph.point x (s+z)))
    ((h.toData.deviation_le _).trans hg) (by linarith) (hp.trans (by linarith))).2.2.2

end Curvature.Parabolic.Continuation.ForcingFive
