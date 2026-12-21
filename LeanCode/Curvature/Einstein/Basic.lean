import Curvature.Einstein.Matrix
import Curvature.LinearAlgebra.OrderedSpectrum

/-!
# Symmetric coefficient matrices in one time and three space dimensions

Definition 27.6. Distances between coefficients are in the Euclidean
operator norm. The embedding into the space of all matrix entries will
be used separately for square-sum estimates.

See `st:einstein-a:setting`.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Sym (n : ℕ) := ↥(selfAdjoint.submodule ℝ (Mat n))
abbrev FirstJet := Fin 4 → Sym 4

theorem symm {n : ℕ} (z : Sym n) : z.val.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (IsSelfAdjoint.isHermitian z.property)

def symmetric {n : ℕ} (A : Mat n) (h : A.IsSymm) : Sym n :=
  ⟨A,Matrix.isHermitian_iff_isSelfAdjoint.mp (Matrix.isHermitian_iff_isSymm.mpr h)⟩

def spatial (z : Mat 4) : Mat 3 := z.submatrix Fin.succ Fin.succ

def row (z : Mat 4) (i : Fin 3) : ℝ := z 0 i.succ

def eta : Sym 4 := symmetric (Matrix.diagonal (fun i => if i = 0 then -1 else 1))
  (Matrix.isSymm_diagonal _)

def regular : Set (Sym 4) := {z | IsUnit z.val}

def admissible : Set (Sym 4) :=
  {z | IsUnit z.val ∧ z.val⁻¹ 0 0 < 0 ∧ (spatial z.val⁻¹).PosDef}

structure Region where
  carrier : Set (Sym 4)
  nonempty : carrier.Nonempty
  compact : IsCompact carrier
  subset : carrier ⊆ admissible

namespace Region

variable (K L : Region) {z : Sym 4}

theorem unit (hz : z ∈ K.carrier) : IsUnit z.val := (K.subset hz).1

theorem time (hz : z ∈ K.carrier) : z.val⁻¹ 0 0 < 0 := (K.subset hz).2.1

theorem positive (hz : z ∈ K.carrier) : (spatial z.val⁻¹).PosDef := (K.subset hz).2.2

def Pair : Prop := K.carrier ⊆ interior L.carrier

def gap : ℝ :=
  sInf ((fun z => Metric.infDist z (interior L.carrier)ᶜ) '' K.carrier)

def thickening : Set (Sym 4) := {z | Metric.infDist z K.carrier ≤ K.gap L / 2}

end Region
end Curvature.Einstein
