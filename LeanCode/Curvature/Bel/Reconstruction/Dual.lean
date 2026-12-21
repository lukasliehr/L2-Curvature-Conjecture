import Curvature.Algebra.Linearity
import Curvature.Algebra.Estimate
import Curvature.Bel.Reconstruction.Table

/-!
# Weyl duality and lengths of the two blocks

Lemma 19.7 (`sc:bel:reconstruction`), parts (a)–(d), in a positively
oriented Lorentz frame. The volume sign is chosen so that a time
row of the dual is the complementary spatial row.
-/

noncomputable section

namespace Curvature.WeylArray

variable {U : Components}

theorem epsilon4_symm : PairSymm epsilon4 :=
  W_symm (by simp [Matrix.IsSymm]) (by simp [Matrix.IsSymm])

def leftDual (U : Components) : Components := (1/2 : ℝ) • B epsilon4 U

theorem leftDual_apply (U : Components) (a b c d : Slot) :
    leftDual U a b c d = (1/2 : ℝ) * ∑ i, ∑ j,
      sign i * sign j * epsilon4 a b i j * U i j c d := by
  simp only [leftDual,B,Pi.smul_apply,smul_eq_mul,epsilon4_symm.exchange _ _ a b]

@[simp] theorem leftDual_add (U V : Components) :
    leftDual (U+V) = leftDual U + leftDual V := by
  funext a b c d
  simp [leftDual_apply,mul_add,Finset.sum_add_distrib]

@[simp] theorem leftDual_neg (U : Components) : leftDual (-U) = -leftDual U := by
  funext a b c d
  simp [leftDual_apply]

theorem leftDual_skew (h : PairSkew U) : PairSkew (leftDual U) :=
  (B_skew epsilon4_skew h).smul _

theorem leftDual_time (h : PairSkew U) (i : Spatial) (c d : Slot) :
    leftDual U 0 i.succ c d = U (left i) (right i) c d := by
  change 1 / 2 * B epsilon4 U 0 i.succ c d = _
  rw [B_pairs epsilon4_skew h]
  simp [delta,ite_mul]

theorem leftDual_space (h : PairSkew U) (i : Spatial) (c d : Slot) :
    leftDual U (left i) (right i) c d = -U 0 i.succ c d := by
  change 1 / 2 * B epsilon4 U (left i) (right i) c d = _
  rw [B_pairs epsilon4_skew h]
  simp [delta,neg_mul,ite_mul]

@[simp] theorem leftDual_W (A D : Block) : leftDual (W A D) = W D (-A) := by
  refine table_ext (leftDual_skew (W_skew A D)) (W_skew _ _) ?_ ?_ ?_ ?_ <;>
    intros <;> simp [leftDual_time (W_skew A D),leftDual_space (W_skew A D)]

theorem IsWeyl.leftDual_eq (h : IsWeyl U) : leftDual U = W (H U) (-E U) := by
  conv_lhs => rw [h.decomposition.1]
  exact leftDual_W _ _

theorem IsWeyl.dual (h : IsWeyl U) : IsWeyl (leftDual U) := by
  obtain ⟨_,ha,hd,ht,hu⟩ := h.decomposition
  rw [h.leftDual_eq]
  exact isWeyl_W hd (by simp [Matrix.IsSymm,ha.eq]) hu (by simp [ht])

theorem IsWeyl.dual_blocks (h : IsWeyl U) :
    E (leftDual U) = H U ∧ H (leftDual U) = -E U := by simp [h.leftDual_eq]

theorem IsWeyl.dual_dual (h : IsWeyl U) : leftDual (leftDual U) = -U := by
  refine table_ext (leftDual_skew h.dual.toPairSkew) (by
    constructor
    · intro a b c d; simp only [Pi.neg_apply,h.first a b c d]
    · intro a b c d; simp only [Pi.neg_apply,h.second a b c d]) ?_ ?_ ?_ ?_ <;>
    intros <;> simp only [leftDual_time h.dual.toPairSkew,leftDual_space h.dual.toPairSkew,
      leftDual_time h.toPairSkew,leftDual_space h.toPairSkew,Pi.neg_apply]

theorem IsWeyl.rightDual (h : IsWeyl U) (a b c d : Slot) :
    leftDual U a b c d = (1/2 : ℝ) * ∑ i, ∑ j,
      sign i * sign j * epsilon4 c d i j * U a b i j := by
  rw [h.dual.exchange,leftDual_apply]
  simp only [h.exchange _ _ a b]

theorem IsWeyl.components (h : IsWeyl U) (i j k l : Spatial) :
    U 0 i.succ 0 j.succ = E U i j ∧
    U i.succ j.succ 0 k.succ = ∑ m, epsilon i j m * H U m k ∧
    U 0 i.succ j.succ k.succ = ∑ m, epsilon j k m * H U m i ∧
    U i.succ j.succ k.succ l.succ = -∑ m, ∑ n, epsilon i j m * epsilon k l n * E U m n := by
  have hd := h.decomposition.2.2.1
  refine ⟨rfl,?_,?_,?_⟩
  · conv_lhs => rw [h.decomposition.1]
    exact W_sst _ _ _ _ _
  · conv_lhs => rw [h.decomposition.1]
    rw [W_tss]
    exact Finset.sum_congr rfl fun m _ => by rw [hd.apply m i]
  · conv_lhs => rw [h.decomposition.1]
    exact W_spatial _ _ _ _ _ _

theorem IsWeyl.length_sq (h : IsWeyl U) :
    lengthSq U = 8 * (blockLengthSq (E U) + blockLengthSq (H U)) := by
  conv_lhs => rw [h.decomposition.1]
  exact lengthSq_W _ _

theorem IsWeyl.dual_length_sq (h : IsWeyl U) : lengthSq (leftDual U) = lengthSq U := by
  rw [h.dual.length_sq,h.dual_blocks.1,h.dual_blocks.2,h.length_sq]
  simp only [blockLengthSq,Matrix.neg_apply,neg_sq,add_comm]

theorem IsWeyl.dual_norm (h : IsWeyl U) : observerNorm (leftDual U) = observerNorm U :=
  congrArg Real.sqrt h.dual_length_sq

end Curvature.WeylArray
