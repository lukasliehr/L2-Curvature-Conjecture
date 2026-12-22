import Curvature.Initial.OverlapCoefficients.Words

/-!
# Shell coefficients in the compact rotation charts

The bound includes the joint variables (time, horizontal point,
height, slope, rotation parameter) and the empty word.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Real Topology ENNReal
noncomputable section

namespace Curvature.Initial.OverlapCoefficients
open Parabolic.Graph (Field Plane)
open Extension.Classical (Choices Setup)
open Annulus (CutoffInput Parameters)
open SpatialRemainders (Source)
open Local.Rotation (Index)
open RotationCharts (Q coords)

set_option synthInstance.maxSize 1536
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {c : Choices} {S : Setup c} {p : Parameters S} {g k : Field}
    {m : ℕ} {i : Index} {z : Domain} {η : ℝ}

theorem chart_of_control (he : 0 ≤ η) (hell : Parabolic.Interior.Elliptic (chartA g i z))
    (hA : Control (chartA g i) A₀ z m (C p m) η)
    (hF : Control (chartF g k i) F₀ z m (C p m) η) :
    Chart g k i z m (L p m) η := by
  have hc := zero_le_one.trans (C_one p m)
  have hl := C_le p m
  have hη := mul_le_mul_of_nonneg_right hl he
  refine ⟨hA.smooth,hF.smooth,hell,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    refine (add_le_add (hA.error j hj) (hF.error j hj)).trans ?_
    have h₀ := mul_le_mul_of_nonneg_right (factor_one m) (mul_nonneg hc he)
    unfold L
    linarith only [h₀]
  · intro j hj
    unfold length
    refine (count_bound hj (show Fintype.card Letter ≤ 8 by
      simp [Letter,SpatialRemainders.Index]) (show 0 ≤ 2 * C p m * η by positivity) _ ?_).trans_eq ?_
    · intro a
      let l := (List.ofFn a).map letter
      have ha : l.length ≤ m := by simpa [l] using hj
      have hb : ∀ v ∈ l, ‖v‖ ≤ 1 := by
        intro v hv
        obtain ⟨t,_,rfl⟩ := List.mem_map.mp hv
        exact unit_letter t
      have hh := add_le_add (hA.change ha hb) (hF.change ha hb)
      rw [Real.norm_eq_abs] at hh
      rw [abs_of_nonneg (by positivity)]
      exact hh.trans_eq (by ring)
    unfold L
    ring
  · intro j k l hj hv
    exact (entry_bound hA.smooth j k l).trans ((hA.word hj hv).trans hl)
  · intro l hj hv
    exact (Real.norm_eq_abs _).symm.trans_le ((hF.word hj hv).trans hl)
  · intro j k l hj hv he'
    exact (entry_bound hA.smooth j k l).trans ((hA.explicit hj hv he').trans hη)
  · intro l hj hv he'
    exact (Real.norm_eq_abs _).symm.trans_le ((hF.explicit hj hv he').trans hη)

theorem estimate (d : CutoffInput p) (hs : d.d.η.toReal ≤ threshold p) (i : Index)
    {u : Plane} (hu : u ∈ coords i) {z : Source} (hx : 5/8 < ‖position z‖ ∧ ‖position z‖ < 2)
    (hp : ‖z.2.2‖ ≤ 1/2) (m : ℕ) :
    Chart d.g d.k i (z,u) m (L p m) d.d.η.toReal := by
  let t : Test p := ⟨⟨d,z,u,Q i,.inl ⟨i,hu,rfl⟩,hx,hp⟩,hs⟩
  exact chart_of_control (p := p) ENNReal.toReal_nonneg (Test.elliptic t) (controls m t).1 (controls m t).2

end Curvature.Initial.OverlapCoefficients
