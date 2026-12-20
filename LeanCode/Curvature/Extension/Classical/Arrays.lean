import Curvature.Extension.Radial.Notation
import Curvature.Extension.Ball.Cutoff
import Curvature.Weighted.Spaces
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Cartesian arrays for constraint extension

Definition 42.1, `st:classical-extension:notation` (part08.tex, lines 70–180).
Each matrix is stored as a nine-entry Euclidean vector. Its symmetric
subspace and the kernel of the three-entry trace inherit this metric.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology RealInnerProductSpace Matrix.Norms.Frobenius

noncomputable section

namespace Curvature.Extension.Classical

abbrev X := Weighted.X
abbrev Spatial := Fin 3
abbrev Angular := Fin 2
abbrev Matrix3 := Radial.Matrix3
abbrev MatArray := EuclideanSpace ℝ (Spatial × Spatial)

/-- The only free cutoff parameter beyond the chosen radial and
transition functions is the width of the ball reflection. -/
structure Choices where
  width : ℝ
  width_range : width ∈ Ioo (0 : ℝ) (1 / 4)
  α : ℝ
  α_range : α ∈ Ioo (0 : ℝ) (1 / 4)
  transition : Radial.Transition

def Choices.reflection (c : Choices) : ℝ → ℝ := Ball.cutoff c.width

abbrev dyadicCutoff : X → ℝ := Weighted.θ

abbrev B (r : ℝ) := Weighted.ball r

def sphere (r : ℝ) := frontier (B r : Set X)

abbrev Ω := Weighted.exterior 1

def normal (x : X) := ‖x‖⁻¹ • x

theorem normal_unit {x : X} (hx : x ≠ 0) : ‖normal x‖ = 1 := by
  rw [normal, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

def Tangential (x v : X) : Prop := ⟪v, normal x⟫ = 0

def roundMetric (x : Metric.sphere (0 : X) 1) (u v : {w : X // Tangential x w}) : ℝ :=
  ⟪u.val, v.val⟫

def annulus (a b : ℝ) : Weighted.Region :=
  ⟨{x | a < ‖x‖ ∧ ‖x‖ < b}, isOpen_Ioo.preimage continuous_norm⟩

abbrev infiniteAnnulus (a : ℝ) : Weighted.Region := Weighted.exterior a

def translate {F : Type*} (h : X) (u : X → F) (x : X) := u (x + h)

/-- The usual matrix operations can be used via this fixed reindexing. -/
def entries : MatArray ≃ₗ[ℝ] Matrix3 where
  toFun A := Matrix.of fun i j => A (i,j)
  invFun A := WithLp.toLp 2 fun ij => A ij.1 ij.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem entries_apply (A : MatArray) (i j : Spatial) : entries A i j = A (i,j) := rfl

@[simp] theorem entries_symm_apply (A : Matrix3) (ij : Spatial × Spatial) :
    entries.symm A ij = A ij.1 ij.2 := rfl

theorem matrix_length_sq (A : MatArray) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, (entries A i j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  rfl

def Sym : Submodule ℝ MatArray where
  carrier := {A | ∀ i j, entries A i j = entries A j i}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro A B hA hB i j
    rw [map_add, Matrix.add_apply, Matrix.add_apply, hA i j, hB i j]
  smul_mem' := by
    intro c A hA i j
    rw [map_smul, Matrix.smul_apply, Matrix.smul_apply, hA i j]

theorem mem_Sym (A : MatArray) : A ∈ Sym ↔ (entries A).IsSymm := by
  constructor
  · intro h
    exact Matrix.IsSymm.ext fun i j => h j i
  · intro h i j
    exact h.apply j i

def trace : MatArray →L[ℝ] ℝ :=
  ∑ i : Spatial, EuclideanSpace.proj (i,i)

@[simp] theorem trace_apply (A : MatArray) : trace A = ∑ i, entries A i i := by
  rw [trace, sum_apply]
  rfl

/-- Symmetric matrices of vanishing Euclidean trace. -/
def Sym0 : Submodule ℝ MatArray := Sym ⊓ trace.ker

theorem mem_Sym0 (A : MatArray) :
    A ∈ Sym0 ↔ (entries A).IsSymm ∧ (entries A).trace = 0 := by
  change A ∈ Sym ∧ trace A = 0 ↔ _
  rw [mem_Sym, trace_apply]
  rfl

def e : MatArray := entries.symm Radial.euclideanMetric

@[simp] theorem entries_e : entries e = 1 := entries.apply_symm_apply _

theorem e_symmetric : e ∈ Sym := (mem_Sym _).mpr (by rw [entries_e]; exact Matrix.isSymm_one)

theorem ae_sym_congr {f g : X → MatArray} {U : Weighted.Region}
    (h : f =ᵐ[Weighted.vol U] g) :
    (∀ᵐ x ∂Weighted.vol U, f x ∈ Sym) ↔ ∀ᵐ x ∂Weighted.vol U, g x ∈ Sym := by
  exact eventually_congr (h.mono fun x hx => by rw [hx])

end Curvature.Extension.Classical
