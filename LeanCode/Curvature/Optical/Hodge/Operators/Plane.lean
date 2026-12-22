import Curvature.Heat.Parameter
import Curvature.Heat.Plane.Coframe
import Curvature.Sharp.Frame.Omega

/-!
# Orthonormal coordinates for the massive operators

For `st:hodge:operators` there need be no given frame and no global
estimate on its derivative. The inverse of the triangular coframe gives
a global smooth orthonormal basis for every admitted metric. The
calculus below also accepts any given smooth orthonormal basis.
-/

open Matrix MeasureTheory Module
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sharp.Frame (Leaf Basis₂)
open Heat.Plane (Comparable)
open Sobolev (axis)

variable {K : ℝ} (P : Comparable K)

private def axes (x : X) (i : Fin 2) : X := ∑ a, P.read x i a • axis a

private theorem axes_ortho (x : X) (i j : Fin 2) :
    P.g x (axes P x i) (axes P x j) = if i = j then 1 else 0 := by
  have he : P.read x * P.matrix x * (P.read x)ᵀ = 1 := by
    rw [← P.coframe_gram x,← Matrix.mul_assoc,P.read_coframe,one_mul,
      ← Matrix.transpose_mul,P.read_coframe,Matrix.transpose_one]
  rw [← Matrix.one_apply (α := ℝ), ← he]
  simp only [axes,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.transpose_apply,Comparable.matrix,Matrix.of_apply,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private def basis (x : X) : Basis₂ :=
  basisOfLinearIndependentOfCardEqFinrank (b := axes P x)
    (Fintype.linearIndependent_iff.mpr fun t ht i => by
      have he := congrArg (P.g x (axes P x i)) ht
      simpa only [map_sum,map_smul,axes_ortho,smul_eq_mul,mul_ite,mul_one,mul_zero,
        Fintype.sum_ite_eq,map_zero] using he) finrank_euclideanSpace.symm

private theorem basis_apply (x : X) (i : Fin 2) : basis P x i = axes P x i :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank ..) i

def framed : Leaf K ⊤ :=
  Heat.Parameter.unrestricted P (basis P)
    (fun i => by
      simp only [basis_apply,axes]
      exact ContDiff.sum fun j _ => (P.read_smooth i j).smul contDiff_const)
    (fun x i j => by rw [basis_apply,basis_apply,axes_ortho])

@[simp] theorem framed_metric : (framed P).P = P := rfl

theorem framed_basis (x : X) (i : Fin 2) :
    (framed P).e x i = ∑ a, P.read x i a • axis a := basis_apply P x i

/-- The coefficients used by the differential and graph constructions.
They can come from either a comparable framed metric or an arbitrary
smooth oriented plane. -/
structure Coordinates where
  e : X → Basis₂
  smooth : ∀ i, ContDiff ℝ ∞ (fun x => e x i)
  omega : X → X → Fin 2 → Fin 2 → ℝ
  omega_skew : ∀ x v i j, omega x v i j = -omega x v j i
  regular : ∀ i, ContDiff ℝ ∞ (fun x => omega x (e x i) 1 0)
  area : Measure X
  finite : IsLocallyFiniteMeasure area
  positive : area.IsOpenPosMeasure

attribute [instance] Coordinates.finite Coordinates.positive

def leafCoordinates {N : ℝ≥0∞} (L : Leaf K N) : Coordinates where
  e := L.e
  smooth := L.smooth
  omega := L.omega
  omega_skew := L.omega_skew
  regular i := (L.P.smooth.clm_apply ((L.gradient_smooth 0).comp
    (contDiff_id.prodMk (L.smooth i)))).clm_apply (L.smooth 1)
  area := L.P.μ
  finite := inferInstance
  positive := inferInstance

instance {N : ℝ≥0∞} : CoeOut (Leaf K N) Coordinates := ⟨leafCoordinates⟩

variable (L : Coordinates)

/-- The coefficient of the infinitesimal rotation in a frame direction. -/
def spin (x : X) (i : Fin 2) : ℝ := L.omega x (L.e x i) 1 0

theorem spin_smooth (i : Fin 2) : ContDiff ℝ ∞ (fun x => spin L x i) := L.regular i

def turn : Matrix (Fin 2) (Fin 2) ℝ := !![0,-1;1,0]

theorem omega_eq (x v : X) (i j : Fin 2) :
    L.omega x v i j = L.omega x v 1 0 * turn i j := by
  fin_cases i <;> fin_cases j <;> simp [turn]
  · linarith [L.omega_skew x v 0 0]
  · exact L.omega_skew x v _ _
  · linarith [L.omega_skew x v 1 1]

end Curvature.Optical.Massive
