import Curvature.Bel.Q.Frame
import Curvature.Algebra.Reconstruction

/-!
# Separated time slots of the Bel–Robinson tensor

Step 4 of Lemma 19.11. The mixed entry with time indices in the
first and third slots contracts the three-dimensional curvature
model with its trace-free Ricci block.
-/

noncomputable section

namespace Curvature.Bel
open WeylArray

theorem contract_spatial {A : Block} (ha : A.IsSymm) (ht : A.trace = 0)
    (i j : Spatial) :
    (∑ m, ∑ n, spatialModel A i m j n * A m n) =
      delta i j * blockLengthSq A - 2 * (A * A) i j := by
  have he (m n : Spatial) :
      spatialModel A i m j n * A m n = delta i j * A m n ^ 2 +
        (if m = n then A i j * A m m else 0) -
        (if i = n then A i m * A m j else 0) -
        (if m = j then A i n * A n j else 0) := by
    rw [spatialModel,ht,zero_div,zero_mul,sub_zero,sub_mul,sub_mul,add_mul]
    have hm : delta m n * A i j * A m n = if m = n then A i j * A m m else 0 := by
      by_cases h : m = n
      · subst n; simp [delta]
      · simp [delta,h]
    have hn : delta i n * A m j * A m n = if i = n then A i m * A m j else 0 := by
      by_cases h : i = n
      · subst n; simp [delta,ha.apply i,mul_comm]
      · simp [delta,h]
    have hj : delta m j * A i n * A m n = if m = j then A i n * A n j else 0 := by
      by_cases h : m = j
      · subst m; simp [delta,ha.apply j]
      · simp [delta,h]
    rw [hm,hn,hj,sq,mul_assoc]
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,← Finset.mul_sum]
  rw [← trace_entries,ht,Matrix.mul_apply,blockLengthSq]
  ring

theorem part_mixed {F : Components} (h : WeylArray.IsWeyl F) (i j : Spatial) :
    part F F 0 i.succ 0 j.succ =
      delta i j * blockLengthSq (E F) - 2 * (E F * E F) i j := by
  have he := (three_dimensional (spatialPart_symm h.toPairSymm)).2
  rw [spatialRicci_eq_E h.trace] at he
  rw [← contract_spatial (E_symm h.toPairSymm) (E_trace h.toPairSkew h.trace)]
  simp only [part,sum_slots,h.first_diag,h.second_diag,sign_succ,
    mul_zero,Finset.sum_const_zero,zero_add,one_mul]
  change (∑ m, ∑ n, spatialPart F i m j n * E F m n) = _
  rw [he]

end Curvature.Bel
