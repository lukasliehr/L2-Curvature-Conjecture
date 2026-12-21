import Curvature.Parabolic.Graph.CoefficientMap.Words
import Curvature.Parabolic.Graph.CoefficientMap.Cost

/-!
# Derivatives of the lifted graph jet

Every Cartesian direction projects onto zero or one Cartesian
ambient direction. In particular both height and time correspond
to the same last coordinate of the ambient fields.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Graph.Coefficient

open RicciCoordinates (grad)
open Sobolev (axis directional coordinateDirections MultiIndex)
set_option synthInstance.maxSize 512

def Allowed (v : Source) : Prop :=
  (position v = 0 ∨ ∃ i : Fin 3, position v = axis i) ∧ ‖direction v‖ ≤ 1

theorem point_last : point 0 1 = axis (Fin.last 2) := by
  apply PiLp.ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [point_vertical]
    simp [axis]
  · rw [point_horizontal]
    simp [axis]; exact Fin.castSucc_ne_last j

theorem point_axis (i : Fin 2) : point (axis i) 0 = axis i.castSucc := by
  apply PiLp.ext
  intro j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [point_vertical]
    simp [axis]; exact Ne.symm (Fin.castSucc_ne_last i)
  · rw [point_horizontal]
    simp [axis]

theorem allowed_time : Allowed (1,0) := by
  refine ⟨Or.inr ⟨Fin.last 2,?_⟩,(direction_bound _).trans ?_⟩
  · simpa only [position_apply,Prod.fst_zero,Prod.snd_zero,PiLp.zero_apply,add_zero] using point_last
  · simp

theorem allowed_plane (i : Fin 2) : Allowed (0,axis i,0) := by
  refine ⟨Or.inr ⟨i.castSucc,?_⟩,(direction_bound _).trans ?_⟩
  · simpa only [position_apply,PiLp.zero_apply,add_zero] using point_axis i
  · simp

theorem allowed_height (i : Fin 3) : Allowed (0,0,axis i) := by
  refine ⟨?_,(direction_bound _).trans (by simp [axis])⟩
  rw [position_apply]
  by_cases hi : i = 0
  · subst i
    exact Or.inr ⟨Fin.last 2,by simpa [axis] using point_last⟩
  · left
    have hh : axis i 0 = 0 := by simp [axis,Ne.symm hi]
    rw [hh,add_zero]
    exact pointMap.map_zero

theorem direction_is_axis {d : ℕ} (a : MultiIndex d) {v : Sobolev.Domain d}
    (hv : v ∈ coordinateDirections a) : ∃ i : Fin d, v = axis i := by
  unfold coordinateDirections at hv
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hv
  exact ⟨i,(List.mem_replicate.mp hi).2⟩

theorem allowed_axes (k : ℕ) (u : MultiIndex 2) (v : MultiIndex 3) :
    ∀ x ∈ Coefficients.axes k u v, Allowed x := by
  intro x hx
  rcases List.mem_append.mp hx with ht | h
  · rw [(List.mem_replicate.mp ht).2]
    exact allowed_time
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hy
    obtain ⟨i,rfl⟩ := direction_is_axis u hd
    exact allowed_plane i
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hy
    obtain ⟨i,rfl⟩ := direction_is_axis v hd
    exact allowed_height i

theorem projected_words {l : List Source} (hl : ∀ x ∈ l, Allowed x)
    (hz : 0 ∉ l.map position) :
    ∃ r : List (Fin 3), r.length = l.length ∧ l.map position = r.map axis := by
  induction l with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons v l ih =>
    obtain ⟨r,hr,he⟩ := ih (fun x hx => hl _ (List.mem_cons_of_mem _ hx))
      (fun hh => hz (List.mem_cons_of_mem _ hh))
    rcases (hl v List.mem_cons_self).1 with hv|⟨i,hi⟩
    · exact (hz (by simp [hv])).elim
    exact ⟨i::r,by simp [hr],by simp [hi,he]⟩

theorem directional_zero {V₀ V₁ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] (f : V₀ → V₁) {l : List V₀}
    (h : 0 ∈ l) : directional l f = 0 := by
  induction l with
  | nil => simp at h
  | cons v l ih =>
    rcases List.mem_cons.mp h with rfl|hh
    · funext x; simp [directional]
    · funext x; simp [directional,ih hh]

end Curvature.Parabolic.Graph.Coefficient
