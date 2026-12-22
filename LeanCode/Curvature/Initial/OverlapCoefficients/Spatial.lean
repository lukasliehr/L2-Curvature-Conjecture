import Curvature.Initial.OverlapCoefficients.Words
import Curvature.Initial.OverlapCoefficients.Spatial.Defs

/-!
# The shell estimates in a fixed orthogonal basis

Here no parameter motion is needed, and either orientation is allowed.
Taking the first six coordinate directions recovers the array convention
of the spatial remainder estimate.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Real Topology ENNReal
noncomputable section

namespace Curvature.Initial.OverlapCoefficients
open Parabolic.Graph (Field Plane)
open RicciCoordinates (Mat)
open Extension.Classical (Choices Setup)
open Annulus (CutoffInput Parameters)
open SpatialRemainders (Source Y direction matrixLength entry)
open Local (rotate)
open Sobolev (directional)
open Parabolic.Graph.Coefficient (directional_pre)

set_option synthInstance.maxSize 1536
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {c : Choices} {S : Setup c} {p : Parameters S} {g k : Field}
    {m : ℕ} {R : Mat 3} {z : Source} {η : ℝ}

section Lift

def lift (v : Source) : Domain := (v,0)

private theorem projected {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Source → V} (hf : ContDiff ℝ ∞ f) (z : Source) (l : List Source) :
    directional (l.map lift) (fun y : Domain => f y.1) (z,0) = directional l f z := by
  let L := ContinuousLinearMap.fst ℝ Source Plane
  change directional (l.map lift) (f ∘ L) (z,0) = _
  rw [directional_pre L hf,List.map_map,show ⇑L ∘ lift = id from rfl,List.map_id]
  rfl

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Source → V} {b : Plane → V}
    (h : Control (fun y => f y.1) b (z,0) m (C p m) η) (hf : ContDiff ℝ ∞ f)

include h hf in
theorem word_bound (l : List SpatialRemainders.Index) (hl : l.length ≤ m) :
    ‖directional (l.map direction) f z‖ ≤ C p m := by
  rw [← projected hf]
  apply h.word (by simpa)
  intro v hv
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  simpa [lift,Prod.norm_def] using unit_direction i

include h hf in
theorem explicit_bound {ι : Type} (a : ι → Source) (ha : ∀ i, ‖a i‖ ≤ 1)
    (he : ∀ i, (a i).2.2 = 0) (l : List ι) (hl : l.length ≤ m) (hj : 0 < l.length) :
    ‖directional (l.map a) f z‖ ≤ C p m * η := by
  rw [← projected hf]
  apply h.explicit (by simpa)
  · intro v hv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    simpa [lift,Prod.norm_def] using ha i
  · cases l with
    | nil => simp at hj
    | cons i l => exact ⟨lift (a i),by simp,he i⟩

end Lift

theorem F₀_le (u : Plane) : |F₀ u| ≤ ‖u‖^2 := by
  have he : 1 ≤ √(1+‖u‖^2) := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hs := Real.sq_sqrt (show 0 ≤ 1+‖u‖^2 by positivity)
  rw [F₀,abs_of_nonneg (sub_nonneg.mpr he)]
  nlinarith only [he,hs]

theorem spatial_of_control (he : 0 ≤ η) (hell : Parabolic.Interior.Elliptic (A g z))
    (ha : ContDiff ℝ ∞ (A g)) (hf : ContDiff ℝ ∞ (F g k))
    (hA : Control (fun y => A g y.1) A₀ (z,0) m (C p m) η)
    (hF : Control (fun y => F g k y.1) F₀ (z,0) m (C p m) η) :
    Spatial g k z m (L p m) η := by
  have hc := zero_le_one.trans (C_one p m)
  have hl := C_le p m
  have hη := mul_le_mul_of_nonneg_right hl he
  have hm := zero_le_one.trans (factor_one m)
  have hi : Fintype.card SpatialRemainders.Index ≤ 8 := by simp [SpatialRemainders.Index]
  have hhalf : factor m * C p m ≤ L p m := by
    rw [L,mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  refine ⟨hell,?_,?_,?_,?_,?_⟩
  · intro j hj
    have hh (a b : Fin 2) :
        SpatialRemainders.length direction (entry (A g) a b) j z ≤ factor m * C p m := by
      apply count_bound hj hi hc
      intro t
      exact (entry_bound ha.contDiffAt a b _).trans (word_bound hA ha _ (by simpa))
    have ht (a b : Fin 2) :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (hh a b) 2
    rw [matrixLength,L,mul_assoc]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    simp only [Fin.sum_univ_two,SpatialRemainders.length]
    linarith only [ht 0 0,ht 0 1,ht 1 0,ht 1 1]
  · intro j hj
    refine le_trans ?_ hhalf
    apply count_bound hj hi hc
    intro t
    exact (Real.norm_eq_abs _).symm.trans_le (word_bound hF hf _ (by simpa))
  · intro j hj hj'
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hhalf he)
    rw [mul_assoc]
    apply count_bound hj (show Fintype.card (Fin 2) ≤ 8 by simp) (mul_nonneg hc he)
    intro t
    exact (Real.norm_eq_abs _).symm.trans_le
      (explicit_bound hF hf Y (fun a => unit_direction (.inl (some a)))
        (fun _ => rfl) _ (by simpa) (by simpa))
  · intro l hl' hj
    exact (Real.norm_eq_abs _).symm.trans_le ((explicit_bound hF hf _
      (fun a => unit_direction (.inl a)) (fun a => by cases a <;> rfl) l hl' hj).trans hη)
  · have hh := hF.error 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hh
    have hv : |F g k z - F₀ z.2.2| ≤ L p m * η := hh.trans hη
    calc
      _ = |F g k z - F₀ z.2.2 + F₀ z.2.2| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le ..).trans (add_le_add hv (F₀_le _))

theorem spatial (d : CutoffInput p) (hs : d.d.η.toReal ≤ threshold p) (hR : Rᵀ * R = 1)
    {z : Source} (hx : 5/8 < ‖position z‖ ∧ ‖position z‖ < 2)
    (hp : ‖z.2.2‖ ≤ 1/2) (m : ℕ) :
    Spatial (rotate R d.g) (rotate R d.k) z m (L p m) d.d.η.toReal := by
  let t : Test p := ⟨⟨d,z,0,fun _ => R,.inr ⟨R,hR,rfl,rfl⟩,hx,hp⟩,hs⟩
  have hg := Local.rotate_smooth R d.smooth_metric
  have hk := Local.rotate_smooth R d.smooth_second
  have hp' := Local.rotate_positive hR d.positive
  exact spatial_of_control (p := p) ENNReal.toReal_nonneg (Test.elliptic t)
    (smooth_A _ hg hp') (smooth_F _ _ hg hk hp' (Local.rotate_symm d.symmetric R))
    (controls m t).1 (controls m t).2

end Curvature.Initial.OverlapCoefficients
