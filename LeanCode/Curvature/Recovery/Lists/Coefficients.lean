import Curvature.Connection.Equations.Commutator
import Curvature.Recovery.Lists.Families

/-!
# Bounds for the connection coefficients

Lemma `st:fd171-1:coefficients`. In a vacuum Coulomb frame the rotational block of `S` vanishes and
its boosts are sums of nine products of spatial entries. Adding the three products of `a_s A_s`
gives `Π`, and the sixteen products of `A^μ A_μ` give `U`. The derivative of `Π` follows from the
product rule for lists.
-/

open Matrix Set
open scoped ContDiff Manifold Topology Pointwise
noncomputable section

namespace Curvature.Recovery

open Connection (Family FrameAlgebra Mat Setting matD matrix D evm)
open Connection.Family

section Algebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] {E : FrameAlgebra B}

/-- The spatial divergence of the connection has nine products of spatial entries. -/
theorem S_unitMat (hc : E.Coulomb) (hm : ∀ l, E.momentum l = 0) :
    UnitMat E (space * space) 9 E.S := by
  have hp (j : Fin 3) : UnitList E (space * space) 9 (E.S 0 j.succ) := by
    rw [E.S_product hm]
    exact (UnitList.sum fun i => UnitList.sum fun m =>
      (space_mat E i m.succ 0).mul (space_mat E i m.succ j.succ)).into _ 9
  intro α β
  refine Fin.cases ?_ (fun i => ?_) α <;> refine Fin.cases ?_ (fun j => ?_) β
  · rw [E.S_zero]
    exact Listed.zero
  · exact hp j
  · rw [E.S_symm]
    exact hp i
  · rw [hc i j]
    exact Listed.zero

/-- The matrix `Π = a_s A_s + S`. -/
theorem P_unitMat (hc : E.Coulomb) (hm : ∀ l, E.momentum l = 0) :
    UnitMat E (conn * conn) 12 E.P :=
  ((UnitMat.sum fun i => (a_list E i).scalar (space_mat E i)).add (S_unitMat hc hm)).into _ 12

/-- The matrix `A^μ A_μ` has sixteen products. -/
theorem square_unitMat : UnitMat E (conn * conn) 16 E.square :=
  ((((time_mat E).mul (time_mat E)).neg).add
    (UnitMat.sum fun i => (space_mat E i).mul (space_mat E i))).into _ 16

/-- The matrix `U = Π - A^μ A_μ`. -/
theorem U_unitMat (hc : E.Coulomb) (hm : ∀ l, E.momentum l = 0) :
    UnitMat E (conn * conn) 28 (E.P - E.square) :=
  ((P_unitMat hc hm).sub square_unitMat).into _ 28

/-- Spatial derivatives of `Π`, with the differentiated factor last. -/
theorem dP_unitMat (hc : E.Coulomb) (hm : ∀ l, E.momentum l = 0) (s : Fin 3) :
    UnitMat E (conn * (space.d + time.d)) 24 (matD (E.d s) E.P) :=
  ((P_unitMat hc hm).d_mul s).into _ 24

end Algebra

section Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- The coefficients of the spatial bracket. -/
theorem spatialBracket_lists (s u p : Fin 3) :
    spatialBracket C s u p ∈ lists (C.family space) 2 1 :=
  lists_of_algebra C (bracket_list C.algebra s u p)

/-- The spatial coefficients of the time bracket. -/
theorem R_lists (l p : Fin 3) : C.R l p ∈ lists (C.family conn) 2 1 := by
  have h := lists_of_algebra C (R_list C.algebra l p)
  rwa [show (C.algebra.R l p).1 = C.R l p from funext fun z => C.ev_R z l p] at h

/-- **Lemma** `st:fd171-1:coefficients`. In a Ricci flat maximal setting with a Coulomb frame, the
bracket coefficients, the matrices `S`, `Π`, `U` and the spatial derivatives of `Π` have lists of
the stated lengths with coefficients of modulus at most one. -/
theorem coefficient_lists (hv : C.metric.Vacuum) (hc : C.Coulomb) :
    (∀ s u p, spatialBracket C s u p ∈ lists (C.family space) 2 1) ∧
    (∀ l p, C.R l p ∈ lists (C.family conn) 2 1) ∧
    MatrixLists (C.family (space * space)) 9 1 C.S ∧
    MatrixLists (C.family (conn * conn)) 12 1 C.Pi ∧
    MatrixLists (C.family (conn * conn)) 28 1 (reducedPotential C) ∧
    ∀ s : Fin 3, MatrixLists (C.family (conn * (space.d + time.d))) 24 1
      (matrix (D I (C.e s.succ)) C.Pi) := by
  have hc' := C.algebra_coulomb hc
  have hm := (C.algebra_vacuum hv).momentum
  refine ⟨spatialBracket_lists C,R_lists C,?_,?_,?_,fun s => ?_⟩
  · simpa only [C.evm_S] using matrixLists_of_algebra C (S_unitMat hc' hm)
  · simpa only [C.evm_P] using matrixLists_of_algebra C (P_unitMat hc' hm)
  · have h := matrixLists_of_algebra C (U_unitMat hc' hm)
    simp only [map_sub,C.evm_P,C.evm_square] at h
    exact h
  · simpa only [C.evm_d,C.evm_P] using matrixLists_of_algebra C (dP_unitMat hc' hm s)

end Setting

end Curvature.Recovery
