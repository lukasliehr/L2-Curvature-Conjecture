import Curvature.Algebra.Reconstruction
import Curvature.Bel.Frame.Alternating

/-!
# The Weyl criterion on the ordered pairs

Lemma 19.7 (`sc:bel:reconstruction`). The forward implication was
proved in the finite Cartan calculation. Here we prove the converse,
including the cyclic identity and the trace of the spatial block.
-/

noncomputable section

namespace Curvature.WeylArray

variable {U : Components} {A D : Block}

theorem W_symm (ha : A.IsSymm) (hd : D.IsSymm) : PairSymm (W A D) := by
  have hw := W_skew A D
  let V : Components := fun a b c d => W A D c d a b
  have hv : PairSkew V := ⟨fun _ _ _ _ => hw.second _ _ _ _, fun _ _ _ _ => hw.first _ _ _ _⟩
  have he : W A D = V := by
    refine table_ext hw hv ?_ ?_ ?_ ?_
    · intro i j
      simp only [V,W_tt]; exact (ha.apply i j).symm
    · intro i j
      simp only [V,W_ts,W_st]; exact (hd.apply i j).symm
    · intro i j
      simp only [V,W_ts,W_st]; exact (hd.apply i j).symm
    · intro i j
      simp only [V,W_ss]; rw [ha.apply i j]
  exact ⟨hw,fun a b c d => congrFun (congrFun (congrFun (congrFun he a) b) c) d⟩

theorem cyclic_sum_eq (h : PairSymm U) (a b c d : Slot) :
    U a b c d + U a c d b + U a d b c = (H U).trace * epsilon4 a b c d := by
  let C : Components := fun i j k l => U i j k l + U i k l j + U i l j k
  have hs : PairSkew C := by
    constructor
    · intro i j k l
      unfold C
      rw [h.first j i k l,h.exchange j k l i,h.first l i j k,
        h.exchange j l i k,h.second i k j l]
      ring
    · intro i j k l
      unfold C
      rw [h.second i j l k,h.second i l k j,h.second i k j l]
      ring
  have hm (i j k l : Slot) : C i j k l = -C i k j l := by
    unfold C
    rw [h.second i k j l,h.second i j l k,h.second i l k j]
    ring
  rw [trace_entries,Fin.sum_univ_three]
  exact alternating_entries hs hm a b c d

theorem W_sst (A D : Block) (i j k : Spatial) :
    W A D i.succ j.succ 0 k.succ = ∑ m, epsilon i j m * D m k := by
  rw [spatial_pair (fun a b => W A D a b 0 k.succ)
    (fun a b => (W_skew A D).first a b _ _)]
  simp

theorem W_tss (A D : Block) (i j k : Spatial) :
    W A D 0 i.succ j.succ k.succ = ∑ m, epsilon j k m * D i m := by
  rw [spatial_pair _ ((W_skew A D).second 0 i.succ)]
  simp

theorem W_spatial (A D : Block) (i j k l : Spatial) :
    W A D i.succ j.succ k.succ l.succ =
      -∑ m, ∑ n, epsilon i j m * epsilon k l n * A m n := by
  rw [spatial_pair (fun a b => W A D a b k.succ l.succ)
    (fun a b => (W_skew A D).first a b _ _)]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [spatial_pair _ ((W_skew A D).second (left m) (right m))]
  simp only [W_ss,Finset.mul_sum,mul_neg,Finset.sum_neg_distrib,mul_assoc]

theorem spatialPart_W (ha : A.IsSymm) (ht : A.trace = 0) (D : Block) :
    spatialPart (W A D) = spatialModel A := by
  let F := spatialPart (W A D) - spatialModel A
  have hs : PairSkew F :=
    PairSkew.sub ⟨fun _ _ _ _ => (W_skew _ _).first _ _ _ _,
      fun _ _ _ _ => (W_skew _ _).second _ _ _ _⟩ (spatialModel_skew _)
  apply sub_eq_zero.mp
  funext i j k l
  refine spatial_pair_zero (fun a b => F a b k l) (fun _ _ => hs.first _ _ _ _) ?_ i j
  intro a
  refine spatial_pair_zero _ (hs.second (barL a) (barR a)) ?_ k l
  intro c
  change W A D (left a) (right a) (left c) (right c) -
    spatialModel A (barL a) (barR a) (barL c) (barR c) = 0
  rw [W_ss,spatialModel_bar ha ht,sub_self]

theorem ricci_W_mixed (A : Block) (hd : D.IsSymm) (l : Spatial) :
    ricci (W A D) 0 l.succ = 0 := by
  have hh (i : Spatial) : W A D i.succ 0 i.succ l.succ =
      -∑ m, epsilon i l m * D i m := by
    rw [(W_skew _ _).first,W_tss]
  rw [ricci_split,(W_skew _ _).first_diag,neg_zero,zero_add]
  simp only [hh,Finset.sum_neg_distrib,neg_eq_zero]
  have he : (∑ i, ∑ m, epsilon i l m * D i m) = -(∑ i, ∑ m, epsilon i l m * D i m) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [epsilon_reverse m l i,hd.apply i m,neg_mul]
  linarith only [he]

theorem ricci_W (ha : A.IsSymm) (hd : D.IsSymm) (ht : A.trace = 0)
    (b d : Slot) : ricci (W A D) b d = 0 := by
  cases b using Fin.cases with
  | zero =>
    cases d using Fin.cases with
    | zero =>
      rw [ricci_split,(W_skew _ _).first_diag,neg_zero,zero_add]
      exact (Finset.sum_congr rfl fun i _ =>
        ((W_skew A D).reverse i.succ 0 i.succ 0).trans (W_tt A D i i)).trans ht
    | succ l => exact ricci_W_mixed _ hd l
  | succ i =>
    cases d using Fin.cases with
    | zero =>
      have ex : ricci (W A D) i.succ 0 = ricci (W A D) 0 i.succ :=
        Finset.sum_congr rfl fun j _ => by rw [(W_symm ha hd).exchange j i.succ j 0]
      rw [ex,ricci_W_mixed _ hd]
    | succ l =>
      rw [ricci_split,W_tt]
      change -A i l + spatialRicci (spatialPart (W A D)) i l = 0
      rw [spatialPart_W ha ht,spatialRicci_model,neg_add_cancel]

theorem isWeyl_W (ha : A.IsSymm) (hd : D.IsSymm) (ht : A.trace = 0) (hu : D.trace = 0) :
    IsWeyl (W A D) where
  toPairSymm := W_symm ha hd
  cyclic a b c d := by rw [cyclic_sum_eq (W_symm ha hd),H_W,hu,zero_mul]
  trace := ricci_W ha hd ht

theorem isWeyl_iff_table :
    IsWeyl U ↔ U = W (E U) (H U) ∧ (E U).IsSymm ∧ (H U).IsSymm ∧
      (E U).trace = 0 ∧ (H U).trace = 0 := by
  refine ⟨IsWeyl.decomposition, ?_⟩
  rintro ⟨he,ha,hd,ht,hu⟩
  exact he.symm ▸ isWeyl_W ha hd ht hu

end Curvature.WeylArray
