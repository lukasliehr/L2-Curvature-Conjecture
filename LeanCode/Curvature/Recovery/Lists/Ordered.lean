import Curvature.Recovery.Lists.Coefficients

/-!
# The ordered time and first-order terms

Lemma `st:fd171-1:ordered`. The time bracket moves `T` inside in `q^m_j T e_m A_l`. The products of
`q` with `T A_l` and of `T q` with `A_l` are written as divergences, and the coefficient `U` of the
first derivatives is quadratic in vacuum with a Coulomb frame.
-/

open Matrix Set
open scoped ContDiff Manifold Topology Pointwise
noncomputable section

namespace Curvature.Recovery

open Connection (Family FrameAlgebra Mat Setting matD matD_smul matrix D evm)
open Connection.Family CurlClasses

section Algebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- The flux `V_sjl = -2 q^s_j T A_l - (T q^s_j) A_l`. -/
def orderedFlux (s j l : Fin 3) : Matrix (Fin 4) (Fin 4) B :=
  -(2:ℝ) • (E.q s j • matD E.T (E.A l.succ)) - E.T (E.q s j) • E.A l.succ

/-- The terms of `N⁽⁴⁾_jl` with a factor two. -/
def orderedTwice (j l : Fin 3) : Matrix (Fin 4) (Fin 4) B :=
  ∑ m, E.d m (E.q m j) • matD E.T (E.A l.succ) -
    ∑ m, (E.q m j * E.a m) • matD E.T (E.A l.succ) -
    ∑ m, E.q m j • ∑ p, E.R m p • matD (E.d p) (E.A l.succ)

/-- The terms of `N⁽⁴⁾_jl` with unit factors. -/
def orderedOnce (j l : Fin 3) : Matrix (Fin 4) (Fin 4) B :=
  -(E.T (E.a j) • matD E.T (E.A l.succ)) + ∑ m, E.d m (E.T (E.q m j)) • E.A l.succ +
    ∑ i, (E.P - E.square) i j.succ • matD (E.D i) (E.A l.succ)

theorem ordered_expansion (j l : Fin 3) :
    -(2:ℝ) • ∑ m, E.q m j • matD E.T (matD (E.d m) (E.A l.succ)) -
        ∑ i, E.T (E.A 0 i j.succ) • matD (E.D i) (E.A l.succ) +
        ∑ i, (E.P - E.square) i j.succ • matD (E.D i) (E.A l.succ) =
      ∑ s, matD (E.d s) (orderedFlux E s j l) +
        ((2:ℝ) • orderedTwice E j l + orderedOnce E j l) := by
  have h : ∑ i, E.T (E.A 0 i j.succ) • matD (E.D i) (E.A l.succ) =
      E.T (E.a j) • matD E.T (E.A l.succ) +
        ∑ m, E.T (E.q m j) • matD (E.d m) (E.A l.succ) := by
    rw [Fin.sum_univ_succ,E.entry_0i]
    rfl
  rw [h]
  simp only [orderedFlux,orderedTwice,orderedOnce,E.matD_time_space,map_sub,map_neg,map_smul,
    matD_smul,smul_add,smul_sub,neg_smul,Finset.sum_neg_distrib,Finset.smul_sum,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,smul_smul]
  abel

theorem orderedFlux_list (s j l : Fin 3) (α β : Fin 4) :
    Listed (E.family divergence) 2 2 (orderedFlux E s j l α β) :=
  ((((q_list E s j).scalar (space_mat E l).T).into divergence 1).scale (c := -2) (b := 2)
      (by norm_num) α β).sub
    (((((q_list E s j).T.scalar (space_mat E l)).into divergence 1) α β).mono subset_rfl le_rfl
      one_le_two)

theorem orderedTwice_unitMat (j l : Fin 3) : UnitMat E source 24 (orderedTwice E j l) :=
  (((UnitMat.sum fun m => ((q_list E m j).d m).scalar (space_mat E l).T).sub
    (UnitMat.sum fun m => ((q_list E m j).mul (a_list E m)).scalar (space_mat E l).T)).sub
    (UnitMat.sum fun m => (q_list E m j).scalar
      (UnitMat.sum fun p => (R_list E m p).scalar ((space_mat E l).d p)))).into source 24

/-- Any frame derivative of a spatial connection matrix. -/
theorem D_space_mat (i : Fin 4) (l : Fin 3) :
    UnitMat E (space.T + space.d) 1 (matD (E.D i) (E.A l.succ)) := by
  refine Fin.cases ?_ (fun m => ?_) i
  · exact (space_mat E l).T.into _ 1
  · exact ((space_mat E l).d m).into _ 1

variable {E} in
theorem orderedOnce_unitMat (hc : E.Coulomb) (hm : ∀ l, E.momentum l = 0) (j l : Fin 3) :
    UnitMat E source 116 (orderedOnce E j l) :=
  ((((a_list E j).T.scalar (space_mat E l).T).neg.add
    (UnitMat.sum fun m => ((q_list E m j).T.d m).scalar (space_mat E l))).add
    (UnitMat.sum fun i => (U_unitMat hc hm i j.succ).scalar (D_space_mat E i l))).into source 116

variable {E} in
theorem orderedRest_list (hc : E.Coulomb) (hm : ∀ l, E.momentum l = 0) (j l : Fin 3)
    (α β : Fin 4) : Listed (E.family source) 140 2
      (((2:ℝ) • orderedTwice E j l + orderedOnce E j l) α β) :=
  ((orderedTwice_unitMat E j l).scale (by norm_num) α β).add
    ((orderedOnce_unitMat hc hm j l α β).mono subset_rfl le_rfl one_le_two)

end Algebra

section Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- The flux `V_sjl = -2 q^s_j T A_l - (T q^s_j) A_l`. -/
def timeFlux (s j l : Fin 3) (p : M) : Mat :=
  (-2 * C.q p s j) • matrix C.T (C.A l.succ) p - C.T (fun q => C.q q s j) p • C.A l.succ p

theorem evm_orderedFlux (s j l : Fin 3) (p : M) :
    evm I p (orderedFlux C.algebra s j l) = timeFlux C s j l p := by
  rw [orderedFlux,timeFlux]
  simp only [frame_ev,smul_smul]
  rfl

/-- **Lemma** `st:fd171-1:ordered`. In a Ricci flat maximal setting with a Coulomb frame, the
ordered time derivative and the first-order terms of the frame commutator are the divergence of
`V_sjl` and a smooth matrix with at most 140 products from the non-divergence table, with
coefficients of modulus at most two. The flux has two products and bound two. -/
theorem ordered_terms (hv : C.metric.Vacuum) (hc : C.Coulomb) (j l : Fin 3) :
    (∀ s, MatrixLists (C.family divergence) 2 2 (timeFlux C s j l)) ∧
    ∃ N : M → Mat, (∀ α β, SmoothScalar I fun p => N p α β) ∧
      MatrixLists (C.family source) 140 2 N ∧
      ∀ p, ∑ m : Fin 3, (-2 * C.q p m j) •
            matrix C.T (matrix (D I (C.e m.succ)) (C.A l.succ)) p -
          ∑ i, matrix C.T (C.A 0) p i j.succ • matrix (D I (C.e i)) (C.A l.succ) p +
          ∑ i, reducedPotential C p i j.succ • matrix (D I (C.e i)) (C.A l.succ) p =
        ∑ s : Fin 3, matrix (D I (C.e s.succ)) (timeFlux C s j l) p + N p := by
  refine ⟨fun s => ?_,fun p => evm I p ((2:ℝ) • orderedTwice C.algebra j l +
    orderedOnce C.algebra j l),smooth_evm _,matrixLists_of_algebra C
      (orderedRest_list (C.algebra_coulomb hc) (C.algebra_vacuum hv).momentum j l),fun p => ?_⟩
  · simpa only [evm_orderedFlux] using matrixLists_of_algebra C (orderedFlux_list C.algebra s j l)
  · have h := congrArg (evm I p) (ordered_expansion C.algebra j l)
    rw [map_add _ (∑ s, _),map_sum] at h
    simp only [C.evm_d,evm_orderedFlux] at h
    rw [← h]
    simp only [frame_ev,Matrix.sub_apply,C.ev_P,C.ev_square,Finset.smul_sum,smul_smul]
    rfl

end Setting

end Curvature.Recovery
