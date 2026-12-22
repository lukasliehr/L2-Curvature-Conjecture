import Curvature.Initial.ScalarPackets.Basic

/-!
# Counting separated centres on the sphere

Lemma `st:scalar-assembly:counting` (ii). Only the auxiliary open
caps of radius h/2 need be disjoint.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere σ sphere_mass)

namespace Fine
variable {C : ℝ} {h : Width} (Q : Fine C h)

theorem packing (s : Finset ↥Q.Z) {A : Set Sphere}
    (hs : ∀ i ∈ s, ball i.val (h.val / 2) ⊆ A) :
    (s.card : ℝ) * (π * (h.val / 2)^2) ≤ σ.real A := by
  have hd : PairwiseDisjoint (↑s : Set ↥Q.Z) (fun i : Q.Z => ball i.val (h.val / 2)) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro w hi hj
    have hi' := mem_ball.mp hi
    have hj' := mem_ball.mp hj
    linarith [Q.separated i j hij,dist_triangle_left i.val j.val w]
  have hn := h.property.1
  have ht := h.property.2
  have he (i : Q.Z) : σ.real (ball i.val (h.val / 2)) = π * (h.val / 2)^2 := by
    rw [(CapArea.real_caps _ (by positivity : 0 ≤ h.val / 2)).1,min_eq_left (by linarith)]
  have heq := measureReal_biUnion_finset (μ := σ) hd (fun _ _ => measurableSet_ball)
  simp only [he,Finset.sum_const,nsmul_eq_mul] at heq
  rw [← heq]
  exact measureReal_mono (iUnion₂_subset hs)

theorem card_le : (Q.Z.card : ℝ) ≤ 16 * (h.val^2)⁻¹ := by
  have hp := h.property.1
  have hm := Q.packing Finset.univ (A := univ) (fun _ _ => subset_univ _)
  rw [sphere_mass,Finset.card_univ,Fintype.card_coe] at hm
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ Real.pi_pos
  linarith

theorem nearby_count (ν : Sphere) (L : ℕ) :
    ((Finset.univ : Finset ↥Q.Z).filter (fun i => dist ν i.val ≤ (L:ℝ) * h.val)).card ≤
      (2*L+1)^2 := by
  have hp := h.property.1
  let s := (Finset.univ : Finset ↥Q.Z).filter (fun i => dist ν i.val ≤ (L:ℝ) * h.val)
  let R := ((L:ℝ) + 1/2) * h.val
  have hr : 0 ≤ R := by unfold R; positivity
  have hm : (s.card:ℝ) * (π * (h.val / 2)^2) ≤ π * R^2 := by
    refine (Q.packing s (A := closedBall ν R) ?_).trans ?_
    · intro i hi w hw
      have hd := (Finset.mem_filter.mp hi).2
      apply mem_closedBall.mpr
      dsimp [R]
      linarith [dist_triangle_right w ν i.val,mem_ball.mp hw]
    rw [(CapArea.real_caps _ hr).2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_min hr (by norm_num))
      (min_le_left R 2) 2) Real.pi_pos.le
  have hx : (s.card:ℝ) ≤ (2*(L:ℝ)+1)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < π * (h.val / 2)^2 by positivity)
    dsimp [R] at hm
    exact hm.trans_eq (by ring)
  change s.card ≤ (2*L+1)^2
  exact_mod_cast hx

private theorem clipped {a b : ℝ} (ha : 0 ≤ a) (hle : a ≤ b) :
    (min b 2)^2 - (min a 2)^2 ≤ b^2 - a^2 := by
  rcases le_total a 2 with he | he
  · rw [min_eq_left he]
    exact sub_le_sub (pow_le_pow_left₀ (le_min (ha.trans hle) (by norm_num)) (min_le_left _ _) 2) le_rfl
  rw [min_eq_right he,min_eq_right (he.trans hle),sub_self]
  exact sub_nonneg.mpr (by gcongr)

theorem ring_count (ν : Sphere) (r : ℕ) :
    ((Finset.univ : Finset ↥Q.Z).filter (fun i =>
      (r:ℝ)*h.val ≤ dist ν i.val ∧ dist ν i.val < ((r:ℝ)+1)*h.val)).card ≤ 16*(1+r) := by
  let s := (Finset.univ : Finset ↥Q.Z).filter (fun i =>
      (r:ℝ)*h.val ≤ dist ν i.val ∧ dist ν i.val < ((r:ℝ)+1)*h.val)
  let a := max 0 ((r:ℝ)-1/2) * h.val
  let b := ((r:ℝ)+3/2) * h.val
  have hp := h.property.1
  have ha : 0 ≤ a := mul_nonneg (le_max_left _ _) hp.le
  have hab : a ≤ b := by
    apply mul_le_mul_of_nonneg_right _ hp.le
    exact max_le (by positivity) (by linarith)
  have hc : ball ν a ⊆ closedBall ν b := fun _ hw =>
    mem_closedBall.mpr ((mem_ball.mp hw).le.trans hab)
  have hm : (s.card:ℝ) * (π * (h.val / 2)^2) ≤ π * (b^2 - a^2) := by
    refine (Q.packing s (A := closedBall ν b \ ball ν a) ?_).trans ?_
    · intro i hi w hw
      obtain ⟨hl,hu⟩ := (Finset.mem_filter.mp hi).2
      have hd := mem_ball.mp hw
      refine ⟨mem_closedBall.mpr ?_,fun hh => ?_⟩
      · dsimp [b]
        linarith [dist_triangle_right w ν i.val]
      have hh' := mem_ball.mp hh
      rw [show a = max 0 (((r:ℝ)-1/2) * h.val) by
        dsimp [a]; rw [max_mul_of_nonneg _ _ hp.le,zero_mul]] at hh'
      rcases lt_max_iff.mp hh' with hh'|hh'
      · exact dist_nonneg.not_gt hh'
      linarith [dist_triangle_left ν i.val w]
    rw [measureReal_sdiff hc measurableSet_ball,(CapArea.real_caps _ (ha.trans hab)).2,
      (CapArea.real_caps _ ha).1,← mul_sub]
    exact mul_le_mul_of_nonneg_left (clipped ha hab) Real.pi_pos.le
  have hd : b^2 - a^2 ≤ 4 * (1+(r:ℝ)) * h.val^2 := by
    unfold a b
    rcases le_total ((r:ℝ)-1/2) 0 with he|he
    · have hzero : (r:ℝ) = 0 := by
        have h1 : (r:ℝ) < 1 := by linarith
        have : r < 1 := by exact_mod_cast h1
        simp [show r = 0 by omega]
      rw [max_eq_left he,hzero]
      nlinarith [sq_nonneg h.val]
    rw [max_eq_right he]
    nlinarith [sq_nonneg h.val]
  have hx : (s.card:ℝ) ≤ 16*(1+(r:ℝ)) := by
    apply le_of_mul_le_mul_right _ (show 0 < π * (h.val / 2)^2 by positivity)
    exact hm.trans ((mul_le_mul_of_nonneg_left hd Real.pi_pos.le).trans_eq (by ring))
  change s.card ≤ 16*(1+r)
  exact_mod_cast hx

end Fine

namespace Partitions
variable (P : Partitions) (h : Width)

theorem neighbor_count (L : ℕ) (i : P.Label h) [DecidablePred (P.near h L i)] :
    (Finset.univ.filter (P.near h L i)).card ≤ P.neighborCount L := by
  have he : Finset.univ.filter (P.near h L i) =
      (Finset.univ : Finset (Fin P.N)) ×ˢ
        ((Finset.univ : Finset ↥(P.fine h).Z).filter (fun j => dist i.2.val j.val ≤ (L:ℝ)*h.val)) := by
    ext j
    simp [near,separation]
  rw [he,Finset.card_product,Finset.card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ ((P.fine h).nearby_count i.2.val L)

end Partitions
end Curvature.Initial.ScalarAssembly
