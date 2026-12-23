import Curvature.Recovery.Lists.Families

/-!
# Quadratic Cartan remainders

Lemma `st:fd171-1:cartan`. The matrices `𝓑_l = a_l A₀ + R_l^p A_p - [A₀,A_l]` and
`𝓗_su = -C_su^p A_p + [A_s,A_u]` are the undifferentiated parts of the time and space Cartan
identities. Their entries have fifteen and fourteen signed products of two connection entries, and
the product rule doubles these numbers.
-/

open Matrix Set
open scoped ContDiff Manifold Topology Pointwise
noncomputable section

namespace Curvature.Recovery

open Connection (Family FrameAlgebra Mat Setting matD matrix D evm)
open Connection.Family

section Algebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- The matrix `𝓑_l` in a frame algebra. -/
def timeRest (l : Fin 3) : Matrix (Fin 4) (Fin 4) B :=
  E.a l • E.A 0 + ∑ p : Fin 3, E.R l p • E.A p.succ - ⁅E.A 0,E.A l.succ⁆

/-- The matrix `𝓗_su` in a frame algebra. -/
def spaceRest (s u : Fin 3) : Matrix (Fin 4) (Fin 4) B :=
  -∑ p : Fin 3, bracketCoeff E s u p • E.A p.succ + ⁅E.A s.succ,E.A u.succ⁆

theorem time_cartan (l : Fin 3) : matD E.T (E.A l.succ) =
    matD (E.d l) (E.A 0) + E.F 0 l.succ + timeRest E l := by
  rw [E.TA,timeRest]
  abel

theorem space_cartan (s u : Fin 3) : E.F s.succ u.succ =
    matD (E.d s) (E.A u.succ) - matD (E.d u) (E.A s.succ) + spaceRest E s u := by
  have h₀ : E.A s.succ 0 u.succ - E.A u.succ 0 s.succ = 0 := by
    rw [E.entry_k',E.entry_k',E.k_symm,sub_self]
  change matD (E.D s.succ) (E.A u.succ) - matD (E.D u.succ) (E.A s.succ) -
    ∑ l, (E.A s.succ l u.succ - E.A u.succ l s.succ) • E.A l + ⁅E.A s.succ,E.A u.succ⁆ = _
  rw [Fin.sum_univ_succ,h₀,zero_smul,zero_add,spaceRest,← add_assoc,← sub_eq_add_neg]
  rfl

theorem timeRest_unitMat (l : Fin 3) : UnitMat E (conn * conn) 15 (timeRest E l) :=
  ((((a_list E l).scalar (time_mat E)).add
    (UnitMat.sum fun p => (R_list E l p).scalar (space_mat E p))).sub
      ((time_mat E).lie (space_mat E l))).into _ 15

theorem spaceRest_unitMat (s u : Fin 3) : UnitMat E (conn * conn) 14 (spaceRest E s u) :=
  ((UnitMat.sum fun p => (bracket_list E s u p).scalar (space_mat E p)).neg.add
    ((space_mat E s).lie (space_mat E u))).into _ 14

theorem d_timeRest (l m : Fin 3) :
    UnitMat E (conn * (space.d + time.d)) 30 (matD (E.d m) (timeRest E l)) :=
  ((timeRest_unitMat E l).d_mul m).into _ 30

theorem d_spaceRest (s u m : Fin 3) :
    UnitMat E (conn * (space.d + time.d)) 28 (matD (E.d m) (spaceRest E s u)) :=
  ((spaceRest_unitMat E s u).d_mul m).into _ 28

theorem T_timeRest (l : Fin 3) :
    UnitMat E (conn * (space.T + time.T)) 30 (matD E.T (timeRest E l)) :=
  (timeRest_unitMat E l).T_mul.into _ 30

end Algebra

section Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- The matrix `𝓑_l = a_l A₀ + R_l^p A_p - [A₀,A_l]`. -/
def timeRemainder (l : Fin 3) (p : M) : Mat :=
  C.a l p • C.A 0 p + ∑ j : Fin 3, C.R l j p • C.A j.succ p -
    Connection.comm (C.A 0 p) (C.A l.succ p)

/-- The matrix `𝓗_su = -C_su^p A_p + [A_s,A_u]`. -/
def spaceRemainder (s u : Fin 3) (p : M) : Mat :=
  -∑ j : Fin 3, spatialBracket C s u j p • C.A j.succ p +
    Connection.comm (C.A s.succ p) (C.A u.succ p)

theorem evm_timeRest (l : Fin 3) (p : M) :
    evm I p (timeRest C.algebra l) = timeRemainder C l p := by
  simp only [timeRest,timeRemainder,frame_ev]

theorem evm_spaceRest (s u : Fin 3) (p : M) :
    evm I p (spaceRest C.algebra s u) = spaceRemainder C s u p := by
  simp only [spaceRest,spaceRemainder,frame_ev,ev_bracketCoeff]

/-- **Lemma** `st:fd171-1:cartan`. The two Cartan identities with the quadratic remainders `𝓑_l`
and `𝓗_su`, and the lists of their frame derivatives. -/
theorem cartan_remainders :
    (∀ l p, matrix C.T (C.A l.succ) p =
      matrix (D I (C.e l.succ)) (C.A 0) p + C.F 0 l.succ p + timeRemainder C l p) ∧
    (∀ s u p, C.F s.succ u.succ p = matrix (D I (C.e s.succ)) (C.A u.succ) p -
      matrix (D I (C.e u.succ)) (C.A s.succ) p + spaceRemainder C s u p) ∧
    (∀ m l : Fin 3, MatrixLists (C.family (conn * (space.d + time.d))) 30 1
      (matrix (D I (C.e m.succ)) (timeRemainder C l))) ∧
    (∀ m s u : Fin 3, MatrixLists (C.family (conn * (space.d + time.d))) 28 1
      (matrix (D I (C.e m.succ)) (spaceRemainder C s u))) ∧
    ∀ l, MatrixLists (C.family (conn * (space.T + time.T))) 30 1
      (matrix C.T (timeRemainder C l)) := by
  refine ⟨fun l p => ?_,fun s u p => ?_,fun m l => ?_,fun m s u => ?_,fun l => ?_⟩
  · have h := congrArg (evm I p) (time_cartan C.algebra l)
    simpa only [frame_ev,evm_timeRest] using h
  · have h := congrArg (evm I p) (space_cartan C.algebra s u)
    simpa only [frame_ev,evm_spaceRest] using h
  · simpa only [C.evm_d,evm_timeRest] using matrixLists_of_algebra C (d_timeRest C.algebra l m)
  · simpa only [C.evm_d,evm_spaceRest] using
      matrixLists_of_algebra C (d_spaceRest C.algebra s u m)
  · simpa only [C.evm_T,evm_timeRest] using matrixLists_of_algebra C (T_timeRest C.algebra l)

end Setting

end Curvature.Recovery
