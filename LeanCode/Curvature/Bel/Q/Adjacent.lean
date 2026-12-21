import Curvature.Bel.Q.Frame
import Curvature.Bel.Reconstruction.Dual

/-!
# Adjacent time slots of the Bel–Robinson tensor

Steps 2 and 3 of Lemma 19.11. Each quadratic product is evaluated before
the two products are added. This separates the temporal sign and the
contraction of the spatial permutation symbols.
-/

noncomputable section

namespace Curvature.Bel
open WeylArray

variable {F : Components}

theorem flux_rotate (A D : Block) (i : Spatial) : flux D (-A) i = flux A D i := by
  rw [flux_cyclic,flux_cyclic]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.neg_apply]
  ring

theorem part_flux (h : WeylArray.IsWeyl F) (i : Spatial) :
    2 * part F F 0 0 0 i.succ = flux (E F) (H F) i := by
  simp only [part,sum_slots,h.first_diag,h.second_diag,sign_succ,mul_zero,
    Finset.sum_const_zero,zero_add,one_mul,flux]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [(h.components r i m 0).2.2.1,Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  change epsilon i m n * H F n r * E F r m = _
  rw [(E_symm h.toPairSymm).apply m r]
  ring

theorem epsilon_sum (i j : Spatial) (x : Spatial → ℝ) :
    (∑ n, (∑ r, epsilon j n r * x r) * (∑ s, epsilon i n s * x s)) =
      delta i j * (∑ r, x r ^ 2) - x i * x j := by
  have he (n : Spatial) :
      (∑ r, epsilon j n r * x r) * (∑ s, epsilon i n s * x s) =
        ∑ r, ∑ s, (epsilon i n s * epsilon j n r) * (x r * x s) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  simp only [he]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,r]
    rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,epsilon_contract,sub_mul,Finset.sum_sub_distrib]
  simp [delta,ite_mul,Finset.mul_sum,sq]

theorem part_adjacent (h : WeylArray.IsWeyl F) (i j : Spatial) :
    part F F 0 0 i.succ j.succ =
      delta i j * blockLengthSq (H F) - (E F * E F) i j - (H F * H F) i j := by
  have hs (m : Spatial) :
      (∑ n : Slot, sign m.succ * sign n * F 0 m.succ j.succ n * F 0 m.succ i.succ n) =
        delta i j * (∑ r, H F r m ^ 2) - E F i m * E F m j - H F i m * H F m j := by
    rw [sum_slots,sign_succ,one_mul,sign_zero,h.second _ _ j.succ 0,h.second _ _ i.succ 0]
    have hw (k n : Spatial) : F 0 m.succ k.succ n.succ = ∑ r, epsilon k n r * H F r m :=
      (h.components m k n 0).2.2.1
    simp only [sign_succ,one_mul,hw]
    rw [epsilon_sum i j (fun r => H F r m)]
    change -1 * -E F m j * -E F m i + _ = _
    rw [(E_symm h.toPairSymm).apply i m,(H_symm h.toPairSkew h.trace).apply j m]
    ring
  rw [part,sum_slots]
  simp only [h.first_diag,mul_zero,Finset.sum_const_zero,zero_add,hs,Finset.sum_sub_distrib,
    ← Finset.mul_sum,Matrix.mul_apply,blockLengthSq]
  rw [Finset.sum_comm (f := fun m r => H F r m ^ 2)]

end Curvature.Bel
