import Curvature.Einstein.SpatialFibre

/-!
# Spatial inversion on the buffered comparison chart

The inverse in Lemma 70.9 (`st:fd094-1:graph-domain`) is unique on
the entire open half ball. The smaller closed ball of radius 7/16
allows compact continuation. Local inverses in the joint variables
then give ambient smoothness even at the initial and final times.
-/

open Metric Set
open scoped ContDiff

namespace Curvature.Exterior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Spatial inverse and displacement in Definition 70.8
(`st:fd094-1:graph-input`). -/
structure GraphInverse (s : ℝ) (P Y : ℝ × E → E) : Prop where
  smooth : Graph.AmbientSmooth (Icc 0 s ×ˢ ball (0 : E) (3/8)) (ball (0 : E) (1/2)) Y
  right : ∀ t ∈ Icc 0 s, ∀ z ∈ ball (0 : E) (3/8), P (t,Y (t,z)) = z
  unique : ∀ t ∈ Icc 0 s, ∀ z ∈ ball (0 : E) (3/8),
    ∀ y ∈ ball (0 : E) (1/2), P (t,y) = z → y = Y (t,z)
  close : ∀ t ∈ Icc 0 s, ∀ z ∈ ball (0 : E) (3/8), ‖Y (t,z) - z‖ < 1/32

variable [FiniteDimensional ℝ E] {s M : ℝ} {P : ℝ × E → E}

/-- The spatial motion estimate forces the initial identity and keeps
every preimage of a point in the smaller ball away from the boundary.
Only the spatial differential is assumed injective. -/
theorem graph_inverse (hs : 0 < s) (hshort : M*s < 1/32)
    (hg : ∀ p ∈ Icc 0 s ×ˢ ball (0 : E) (1/2),
      Coarea.ExtendsAt ∞ (Icc 0 s ×ˢ ball 0 (1/2)) p P)
    (hi : ∀ t ∈ Icc 0 s, ∀ y ∈ ball (0 : E) (1/2),
      Function.Injective (fderiv ℝ (fun x => P (t,x)) y))
    (hd : ∀ t ∈ Icc 0 s, ∀ y ∈ ball (0 : E) (1/2), ‖P (t,y) - y‖ ≤ M*t) :
    ∃ Y : ℝ × E → E, GraphInverse s P Y := by
  let I := Icc 0 s
  let D := closedBall (0 : E) (7/16)
  have hD : D ⊆ ball (0 : E) (1/2) := closedBall_subset_ball (by norm_num)
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
    (hd s (right_mem_Icc.mpr hs.le) 0 (mem_ball_self (by norm_num)))) hs
  have h0 (x) (hx : x ∈ D) : P (0,x) = x := by
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    simpa only [mul_zero] using hd 0 (left_mem_Icc.mpr hs.le) x (hD hx)
  have hext (p) (hp : p ∈ I ×ˢ D) : Coarea.ExtendsAt ∞ (I ×ˢ D) p P := by
    obtain ⟨g,U,ho,hm,hg,he⟩ := hg p ⟨hp.1,hD hp.2⟩
    exact ⟨g,U,ho,hm,hg,fun _ h => he ⟨⟨h.1.1,hD h.1.2⟩,h.2⟩⟩
  have hpre (t) (ht : t ∈ I) (z) (hz : z ∈ ball (0 : E) (3/8))
      (x) (hx : x ∈ ball (0 : E) (1/2)) (he : P (t,x) = z) :
      ‖x - z‖ < 1/32 ∧ x ∈ ball (0 : E) (7/16) := by
    have h : ‖x - z‖ < 1/32 := by
      rw [norm_sub_rev,← he]
      exact (hd t ht x hx).trans_lt ((mul_le_mul_of_nonneg_left ht.2 hM).trans_lt hshort)
    have hx' : ‖x‖ < 13/32 := by linarith [norm_sub_norm_le x z,mem_ball_zero_iff.mp hz]
    exact ⟨h,mem_ball_zero_iff.mpr (hx'.trans (by norm_num))⟩
  have hpath (z) (hz : z ∈ ball (0 : E) (3/8)) :=
    Einstein.spatial_fibre hs (ball_subset_ball (by norm_num : (3:ℝ)/8 ≤ 7/16) hz) hext h0
      (fun t ht x hx he => ⟨(hpre t ht z hz x (hD hx) he).2,hi t ht x (hD hx)⟩)
  choose! y hy he using hpath
  let Y : ℝ × E → E := fun p => y p.2 p.1
  have hY (t) (ht : t ∈ I) (z) (hz : z ∈ ball (0 : E) (3/8)) :
      Y (t,z) ∈ ball (0 : E) (7/16) := (hy z hz).maps ht
  have hu (t) (ht : t ∈ I) (z) (hz : z ∈ ball (0 : E) (3/8))
      (x) (hx : x ∈ ball (0 : E) (1/2)) (h : P (t,x) = z) : x = Y (t,z) :=
    (he z hz t ht).2 x (ball_subset_closedBall (hpre t ht z hz x hx h).2) h
  refine ⟨Y,⟨⟨fun p hp => hD (ball_subset_closedBall (hY _ hp.1 _ hp.2)),?_⟩,
    fun t ht z hz => (he z hz t ht).1,hu,fun t ht z hz => (hpre t ht z hz _
      (hD (ball_subset_closedBall (hY t ht z hz))) (he z hz t ht).1).1⟩⟩
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  have hx := ball_subset_closedBall (hY t ht z hz)
  obtain ⟨g,_,V,_,_,ho,hm,hg,_,hb,hright,_⟩ := Einstein.SpatialFibre.local_inverse
    ht (hY t ht z hz) (he z hz t ht).1 (hext _ ⟨ht,hx⟩) (hi t ht _ (hD hx))
  exact ⟨g,V,ho,hm,hg,fun q h => hu q.1 h.1.1 q.2 h.1.2 (g q)
    (hD (ball_subset_closedBall (hb h.2))) (hright q h.2 h.1.1)⟩

end Curvature.Exterior
