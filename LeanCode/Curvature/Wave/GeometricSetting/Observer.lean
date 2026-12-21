import Curvature.Wave.GeometricSetting.Fibre

/-!
# Scalar stress tensor and positive observer lengths

Definition 18.12 (`st:wave:geometric-setting`). Contract each lower index
against the inverse observer metric. The frame calculation for a two-tensor
does not require symmetry.
-/

open Matrix Module
open scoped Matrix
noncomputable section

namespace Curvature.Wave.CoordinateMetric

variable {d m : ℕ}

def stress (G : Mat m) (A : Vec m) : Mat m :=
  vecMulVec A A - ((A ⬝ᵥ G⁻¹ *ᵥ A) / 2) • G

theorem stress_apply (G : Mat m) (A x y : Vec m) :
    pair (stress G A) x y =
      (A ⬝ᵥ x) * (A ⬝ᵥ y) - (A ⬝ᵥ G⁻¹ *ᵥ A) / 2 * pair G x y := by
  rw [pair_apply,stress,sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,
    smul_eq_mul,vecMulVec_mulVec,dotProduct_smul,op_smul_eq_mul,dotProduct_comm x A,pair_apply]

theorem stress_symm {G : Mat m} (hs : G.IsSymm) (A : Vec m) :
    (stress G A).IsSymm := by
  rw [Matrix.IsSymm,stress,transpose_sub,transpose_vecMulVec,transpose_smul,hs.eq]

/-- Inverse observer metric in the coordinate basis. -/
def observerInverse (G : Mat m) (X : Vec m) : Mat m :=
  G⁻¹ + (2 : ℝ) • vecMulVec X X

def covectorSq (G : Mat m) (X A : Vec m) : ℝ := A ⬝ᵥ observerInverse G X *ᵥ A

def covariantSq (G : Mat m) (X : Vec m) (P : Mat m) : ℝ :=
  ∑ i, ∑ j, observerInverse G X i j * (P i ⬝ᵥ observerInverse G X *ᵥ P j)

theorem observerInverse_apply (G : Mat m) (X A B : Vec m) :
    A ⬝ᵥ observerInverse G X *ᵥ B =
      (A ⬝ᵥ G⁻¹ *ᵥ B) + 2 * (A ⬝ᵥ X) * (B ⬝ᵥ X) := by
  rw [observerInverse,add_mulVec,dotProduct_add,smul_mulVec,dotProduct_smul,smul_eq_mul,
    vecMulVec_mulVec,dotProduct_smul,op_smul_eq_mul,dotProduct_comm X B,mul_assoc]

variable {G : Mat (d+1)} {X : Vec (d+1)} {b : Basis (Fin (d+1)) ℝ (Vec (d+1))}

theorem observerInverse_form (h : Lorentz G) (X A B : Vec (d+1)) :
    A ⬝ᵥ observerInverse G X *ᵥ B =
      Observer.form (pair G) X (raise G A) (raise G B) := by
  rw [observerInverse_apply,Observer.form_apply,pair_raise h,pair_raise h,pair_raise h]
  rfl

theorem observerInverse_pos (h : Lorentz G) (hX : pair G X X = -1) :
    (observerInverse G X).PosDef := by
  have hs : (observerInverse G X).IsSymm := by
    rw [Matrix.IsSymm,observerInverse,transpose_add,transpose_smul,transpose_vecMulVec,h.symm.inv.eq]
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hs)
  intro A hA
  have hra : raise G A ≠ 0 := by
    intro he
    apply hA
    rw [← lower_raise h A,he,lower,mulVec_zero]
  obtain ⟨_,hb⟩ := h.frame
  rw [star_trivial,observerInverse_form h]
  exact hb.observer_pos (pair_swap h.symm) hX hra

theorem observerInverse_frame (h : Lorentz G) (hb : Frame G b) (hx : b 0 = X)
    (A B : Vec (d+1)) :
    A ⬝ᵥ observerInverse G X *ᵥ B = ∑ i, (A ⬝ᵥ b i) * (B ⬝ᵥ b i) := by
  subst X
  rw [observerInverse_form h,hb.ortho.bilinear]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hb.ortho.coord,← hb.ortho.coord,Observer.form_apply,Observer.form_apply,
    pair_raise h,pair_raise h,pair_raise h,pair_raise h,hb i 0]
  by_cases hi : i = 0 <;> simp [hi]
  ring

theorem covectorSq_frame (h : Lorentz G) (hb : Frame G b) (hx : b 0 = X)
    (A : Vec (d+1)) :
    covectorSq G X A = ∑ i, (A ⬝ᵥ b i) ^ 2 := by
  simp only [covectorSq,observerInverse_frame h hb hx,sq]

theorem covariantSq_frame (h : Lorentz G) (hb : Frame G b) (hx : b 0 = X)
    (P : Mat (d+1)) :
    covariantSq G X P = ∑ i, ∑ j, (pair P (b i) (b j)) ^ 2 := by
  let L := observerInverse G X
  have hr (j) :
      (∑ i, ∑ k, L i k * ((P i ⬝ᵥ b j) * (P k ⬝ᵥ b j))) =
        ∑ i, (pair P (b i) (b j)) ^ 2 := by
    calc
      _ = (P *ᵥ b j) ⬝ᵥ L *ᵥ (P *ᵥ b j) := by
        rw [dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mulVec_apply_eq_sum L,Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [mulVec_apply, Matrix.row]
        ring
      _ = _ := by
        rw [show L = observerInverse G X from rfl,observerInverse_frame h hb hx]
        exact Finset.sum_congr rfl fun i _ => by rw [pair_apply,dotProduct_comm (b i),sq]
  rw [covariantSq,Finset.sum_comm (f := fun i j => (pair P (b i) (b j)) ^ 2)]
  simp_rw [← hr,observerInverse_frame h hb hx,Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem energy_eq (hX : pair G X X = -1) (A : Vec (d+1)) :
    pair (stress G A) X X = covectorSq G X A / 2 := by
  rw [stress_apply,hX,covectorSq,observerInverse_apply]
  ring

end Curvature.Wave.CoordinateMetric
