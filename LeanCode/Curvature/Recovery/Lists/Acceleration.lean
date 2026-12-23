import Curvature.Connection.Equations.Components
import Curvature.Recovery.Lists.Cartan

/-!
# The acceleration term of the frame commutator

Lemma `st:fd171-1:acceleration`. In vacuum the difference `J_l = T F_0l - e_s F_sl` is a sum of 59
signed products of a connection and a curvature entry. Differentiating the time Cartan identity
once more in time gives `T² A_l`, and the product `a_j e_s F_sl` is written as a divergence.
-/

open Matrix Set
open scoped ContDiff Manifold Topology Pointwise
noncomputable section

namespace Curvature.Recovery

open Connection (Family FrameAlgebra Mat Setting matD matD_smul matrix D evm)
open Connection.Family CurlClasses

section Algebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- The undifferentiated part `J_l` of the evolution of the electric curvature. -/
def curvatureRest (l : Fin 3) : Matrix (Fin 4) (Fin 4) B :=
  -∑ v : Fin 3, E.β v • E.F v.succ l.succ -
    ∑ s : Fin 3, ∑ v : Fin 3, E.r s v l • E.F s.succ v.succ +
    ∑ s : Fin 3, E.a s • E.F s.succ l.succ + ∑ s : Fin 3, (E.q s l - E.k l s) • E.F 0 s.succ -
    ⁅E.A 0,E.F 0 l.succ⁆ + ∑ s : Fin 3, ⁅E.A s.succ,E.F s.succ l.succ⁆

/-- The matrix `N⁽³⁾_jl` without its factor two. -/
def accelerationRest (j l : Fin 3) : Matrix (Fin 4) (Fin 4) B :=
  ∑ s : Fin 3, E.d s (E.a j) • E.F s.succ l.succ - E.a j • (curvatureRest E l +
    matD (E.d l) (matD E.T (E.A 0)) + E.a l • matD E.T (E.A 0) +
    ∑ p, E.R l p • matD (E.d p) (E.A 0) + matD E.T (timeRest E l))

variable {E}

theorem T_electric (hv : E.Vacuum) (l : Fin 3) : matD E.T (E.F 0 l.succ) =
    ∑ s, matD (E.d s) (E.F s.succ l.succ) + curvatureRest E l := by
  rw [hv.T_F,FrameAlgebra.divF,curvatureRest]
  abel

/-- The second time derivative of `A_l`. -/
theorem T_T_space (hv : E.Vacuum) (l : Fin 3) : matD E.T (matD E.T (E.A l.succ)) =
    ∑ s, matD (E.d s) (E.F s.succ l.succ) + (curvatureRest E l +
      matD (E.d l) (matD E.T (E.A 0)) + E.a l • matD E.T (E.A 0) +
      ∑ p, E.R l p • matD (E.d p) (E.A 0) + matD E.T (timeRest E l)) := by
  conv_lhs => rw [time_cartan E l]
  rw [map_add,map_add,T_electric hv,E.matD_time_space]
  abel

theorem acceleration_expansion (hv : E.Vacuum) (j l : Fin 3) :
    -(2:ℝ) • (E.a j • matD E.T (matD E.T (E.A l.succ))) =
      ∑ s : Fin 3, matD (E.d s) (-(2:ℝ) • (E.a j • E.F s.succ l.succ)) +
        (2:ℝ) • accelerationRest E j l := by
  rw [T_T_space hv,accelerationRest]
  simp only [map_neg,map_smul,matD_smul,smul_add,smul_sub,neg_smul,Finset.sum_neg_distrib,
    Finset.smul_sum,Finset.sum_add_distrib]
  abel

variable (E)

theorem curvatureRest_unitMat (l : Fin 3) : UnitMat E (conn * curv) 59 (curvatureRest E l) :=
  (((((((UnitMat.sum fun v => (UnitList.sum fun i => r_list E i v i).scalar
      (curv_mat E v.succ l.succ)).neg).sub
    (UnitMat.sum fun s => UnitMat.sum fun v => (r_list E s v l).scalar
      (curv_mat E s.succ v.succ))).add
    (UnitMat.sum fun s => (a_list E s).scalar (curv_mat E s.succ l.succ))).add
    (UnitMat.sum fun s => ((q_list E s l).sub (k_list E l s)).scalar (curv_mat E 0 s.succ))).sub
    ((time_mat E).lie (curv_mat E 0 l.succ))).add
    (UnitMat.sum fun s => (space_mat E s).lie (curv_mat E s.succ l.succ))).into _ 59

theorem accelerationRest_unitMat (j l : Fin 3) :
    UnitMat E source 100 (accelerationRest E j l) :=
  ((UnitMat.sum fun s => ((a_list E j).d s).scalar (curv_mat E s.succ l.succ)).sub
    ((a_list E j).scalar (((((curvatureRest_unitMat E l).add ((time_mat E).T.d l)).add
      ((a_list E l).scalar (time_mat E).T)).add
      (UnitMat.sum fun p => (R_list E l p).scalar ((time_mat E).d p))).add
      (T_timeRest E l)))).into source 100

theorem acceleration_flux (j l s : Fin 3) (α β : Fin 4) :
    Listed (E.family divergence) 1 2 ((-(2:ℝ) • (E.a j • E.F s.succ l.succ)) α β) :=
  (((a_list E j).scalar (curv_mat E s.succ l.succ)).into divergence 1).scale (by norm_num) α β

end Algebra

section Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- **Lemma** `st:fd171-1:acceleration`. In a Ricci flat maximal setting, `-2 a_j T² A_l` is the
divergence of `-2 a_j F_sl` and a smooth matrix with at most 141 products from the non-divergence
table, with coefficients of modulus at most four. The flux has one product and bound two. -/
theorem acceleration_term (hv : C.metric.Vacuum) (j l : Fin 3) :
    (∃ N : M → Mat, (∀ α β, SmoothScalar I fun p => N p α β) ∧
      MatrixLists (C.family source) 141 4 N ∧
      ∀ p, (-2 * C.a j p) • matrix C.T (matrix C.T (C.A l.succ)) p =
        ∑ s : Fin 3, matrix (D I (C.e s.succ))
          (fun q => (-2 * C.a j q) • C.F s.succ l.succ q) p + N p) ∧
    ∀ s : Fin 3, MatrixLists (C.family divergence) 1 2
      fun q => (-2 * C.a j q) • C.F s.succ l.succ q := by
  have hf (s : Fin 3) (q : M) : evm I q (-(2:ℝ) • (C.algebra.a j • C.algebra.F s.succ l.succ)) =
      (-2 * C.a j q) • C.F s.succ l.succ q := by
    simp only [frame_ev,smul_smul]
  refine ⟨⟨fun p => evm I p ((2:ℝ) • accelerationRest C.algebra j l),smooth_evm _,
    matrixLists_of_algebra C fun α β =>
      ((accelerationRest_unitMat C.algebra j l).scale (b := 2) (by norm_num) α β).mono subset_rfl
        (by norm_num) (by norm_num),fun p => ?_⟩,fun s => ?_⟩
  · have h := congrArg (evm I p) (acceleration_expansion (C.algebra_vacuum hv) j l)
    rw [map_add,map_sum] at h
    simp only [C.evm_d,hf] at h
    rw [← h]
    simp only [frame_ev,smul_smul]
  · simpa only [hf] using matrixLists_of_algebra C (acceleration_flux C.algebra j l s)

end Setting

end Curvature.Recovery
