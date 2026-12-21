import Curvature.Bel.Conventions

/-!
# Null directions and screen components

Definition 19.13 (`st:bel:null-def`). The observer frame is ordered
as time, the two screen directions and the final spatial unit normal.
All contractions are on the original tensors. Screen matrices carry
both ordered indices.
-/

open Module
noncomputable section

namespace Curvature.Bel.Null

abbrev Index := Fin 2
abbrev Vector := Index → ℝ
abbrev Square := Matrix Index Index ℝ

def J : Square := !![0,1;-1,0]

def rotate (v : Vector) : Vector := J.mulVec v

def rotateFirst (A : Square) : Square := J * A

theorem rotate_apply (v : Vector) (A : Square) (j : Index) :
    rotate v 0 = v 1 ∧ rotate v 1 = -v 0 ∧
    rotateFirst A 0 j = A 1 j ∧ rotateFirst A 1 j = -A 0 j := by
  simp [rotate,rotateFirst,Matrix.mulVec,dotProduct,Matrix.mul_apply,Fin.sum_univ_two,J]

def vectorSq (v : Vector) : ℝ := ∑ i, v i ^ 2

def squareSq (A : Square) : ℝ := ∑ i, ∑ j, A i j ^ 2

def lastColumn (A : Block) : Vector := fun i => A i.castSucc 2

def screen (A : Block) : Square := Matrix.of fun i j => A i.castSucc j.castSucc

def traceFree (A : Block) : Square := screen A - ((screen A).trace / 2) • (1 : Square)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def outgoing (b : Basis Slot ℝ V) := b 0 + b 3

def incoming (b : Basis Slot ℝ V) := b 0 - b 3

def axis (b : Basis Slot ℝ V) (i : Index) := b i.castSucc.succ

theorem null_pairings {L : V ≃ₗ[ℝ] Dual ℝ V} {b : Basis Slot ℝ V}
    (hb : Observer.LorentzFrame L.toLinearMap b 0) :
    L (outgoing b) (outgoing b) = 0 ∧ L (incoming b) (incoming b) = 0 ∧
    L (outgoing b) (incoming b) = -2 ∧ L (b 0) (outgoing b) = -1 ∧
    L (b 0) (incoming b) = -1 := by
  have he (i j : Slot) : L (b i) (b j) =
      if i = j then (if i = 0 then -1 else 1) else 0 := hb i j
  norm_num [outgoing,incoming,map_add,map_sub,he,LinearMap.add_apply,LinearMap.sub_apply,
    show (3 : Slot) ≠ 0 by decide,show (0 : Slot) ≠ 3 by decide]

variable [FiniteDimensional ℝ V] (b : Basis Slot ℝ V) (F : Tensor V 0 4)

def alpha : Square :=
  Matrix.of fun i j => value F (outgoing b) (axis b i) (outgoing b) (axis b j)

def alphaBar : Square :=
  Matrix.of fun i j => value F (incoming b) (axis b i) (incoming b) (axis b j)

def beta : Vector :=
  fun i => (1/2) * value F (axis b i) (outgoing b) (incoming b) (outgoing b)

def betaBar : Vector :=
  fun i => (1/2) * value F (axis b i) (incoming b) (incoming b) (outgoing b)

def rho : ℝ := (1/4) * value F (incoming b) (outgoing b) (incoming b) (outgoing b)

def sigma (L : V ≃ₗ[ℝ] Dual ℝ V) (o : Orientation ℝ V Slot) : ℝ :=
  rho b (leftDual L o F)

end Curvature.Bel.Null
