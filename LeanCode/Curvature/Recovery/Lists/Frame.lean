import Curvature.Recovery.Lists.Acceleration
import Curvature.Recovery.Lists.Mixed
import Curvature.Recovery.Lists.Ordered

/-!
# Frame commutator in the three generator families

Lemma `st:fd171-1:frame`. The scalar commutator with the frame field `e_j` in vacuum has a rotation
term, a mixed term, an acceleration term and the ordered time and first-order terms. The rotation
term is a sum over `p` of contracted second derivatives with coefficients `(A_m)^p_j`. The other
three are the subjects of the preceding lemmas, and the lengths add.
-/

open Matrix Set
open scoped ContDiff Manifold Topology Pointwise
noncomputable section

namespace Curvature.Recovery

open Connection (Family FrameAlgebra Mat Setting matD matrix D evm sign operatorComm)
open Connection.Family CurlClasses

section Algebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- The commutator `[□,e_j] A_l` after the second-order split. -/
def frameCommutator (j l : Fin 3) : Matrix (Fin 4) (Fin 4) B :=
  (2:ℝ) • ∑ m, ∑ p, E.r m p j • matD (E.d m) (matD (E.d p) (E.A l.succ)) +
    -(2:ℝ) • ∑ m, E.k m j • matD (E.d m) (matD E.T (E.A l.succ)) +
    -(2:ℝ) • (E.a j • matD E.T (matD E.T (E.A l.succ))) +
    (-(2:ℝ) • ∑ m, E.q m j • matD E.T (matD (E.d m) (E.A l.succ)) -
      ∑ i, E.T (E.A 0 i j.succ) • matD (E.D i) (E.A l.succ) +
      ∑ i, (E.P - E.square) i j.succ • matD (E.D i) (E.A l.succ))

/-- The flux of the frame commutator. -/
def frameFlux (s j l : Fin 3) : Matrix (Fin 4) (Fin 4) B :=
  orderedFlux E s j l + -(2:ℝ) • (E.a j • E.F s.succ l.succ)

theorem frameFlux_list (s j l : Fin 3) (α β : Fin 4) :
    Listed (E.family divergence) 3 2 (frameFlux E s j l α β) :=
  (orderedFlux_list E s j l α β).add (acceleration_flux E j l s α β)

variable {E}

theorem frame_expansion (hv : E.Vacuum) (hc : E.Coulomb) (he : ElectricSelection E)
    (j l : Fin 3) : ∃ N P : Matrix (Fin 4) (Fin 4) B,
      (∀ α β, Listed (E.family source) 788 4 (N α β)) ∧
      (∀ α β, Listed (nullSet E) 18 2 (P α β)) ∧
      frameCommutator E j l = ∑ s, matD (E.d s) (frameFlux E s j l) + N + P := by
  obtain ⟨N₂,P₂,hN₂,hP₂,h₂⟩ := mixed_expansion he j l
  let f (p m : Fin 3) := E.r m p j
  have hf (p m : Fin 3) : f p m = (1:ℝ) • E.A m.succ p.succ j.succ := (one_smul ℝ _).symm
  let N₁ : Matrix (Fin 4) (Fin 4) B := ∑ p, contractedBracket E (f p) p l
  let P₁ : Matrix (Fin 4) (Fin 4) B := ∑ p, contractedPrincipal E (f p) p l
  have h₁ : ∑ m, ∑ p, E.r m p j • matD (E.d m) (matD (E.d p) (E.A l.succ)) = P₁ + N₁ := by
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => contracted_second E (f p) p l
  have hN₁ : UnitMat E source 54 N₁ :=
    (UnitMat.sum fun p => contractedBracket_list (fun m => r_list E m p j) p l).into source 54
  have hP₁ (α β : Fin 4) : Listed (nullSet E) 6 1 (P₁ α β) := by
    have h := Listed.sum_fin fun p => contractedPrincipal_list (abs_one.le) (hf p) p l α β
    rw [← Matrix.sum_apply] at h
    exact h
  refine ⟨(2:ℝ) • N₁ + N₂ + (2:ℝ) • accelerationRest E j l +
    ((2:ℝ) • orderedTwice E j l + orderedOnce E j l),(2:ℝ) • P₁ + P₂,fun α β => ?_,fun α β => ?_,?_⟩
  · exact ((((hN₁.scale (b := 4) (by norm_num) α β).add
      ((hN₂ α β).mono subset_rfl le_rfl (by norm_num))).add
      (((accelerationRest_unitMat E j l).scale (b := 4) (by norm_num) α β).mono subset_rfl
        (show 100 ≤ 141 by norm_num) le_rfl)).add
      ((orderedRest_list hc hv.momentum j l α β).mono subset_rfl le_rfl (by norm_num)))
  · exact ((hP₁ α β).smul 2 (by norm_num)).add (hP₂ α β)
  · rw [frameCommutator,h₁,h₂,acceleration_expansion hv,ordered_expansion]
    simp only [frameFlux,map_add,Finset.sum_add_distrib,smul_add]
    abel

end Algebra

section Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- The exterior argument `-2 q^s_j T A_l - (T q^s_j) A_l - 2 a_j F_sl`. -/
def commutatorFlux (s j l : Fin 3) (p : M) : Mat :=
  (-2 * C.q p s j) • matrix C.T (C.A l.succ) p - C.T (fun q => C.q q s j) p • C.A l.succ p -
    (2 * C.a j p) • C.F s.succ l.succ p

theorem evm_frameFlux (s j l : Fin 3) (p : M) :
    evm I p (frameFlux C.algebra s j l) = commutatorFlux C s j l p := by
  rw [frameFlux,map_add,evm_orderedFlux,commutatorFlux,sub_eq_add_neg _ ((2 * C.a j p) • _)]
  refine congrArg (timeFlux C s j l p + ·) ?_
  simp only [frame_ev,smul_smul,neg_mul]
  exact neg_smul _ _

/-- The commutator with a frame field in a Ricci flat setting is the value of `frameCommutator`. -/
theorem evm_frameCommutator (hv : C.metric.Vacuum) (j l : Fin 3) (p : M) :
    matrix (operatorComm C.box (D I (C.e j.succ))) (C.A l.succ) p =
      evm I p (frameCommutator C.algebra j l) := by
  ext α β
  have hf : SmoothScalar I fun q => C.A l.succ q α β := C.smooth_A l.succ α β
  refine (C.box_frame hv hf j p).trans ?_
  rw [C.box_frame_second hf,C.box_frame_first,frameCommutator]
  simp only [frame_ev,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,C.ev_P,C.ev_square,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_neg_distrib,add_mul,sub_mul,neg_mul]
  change 2 * _ - 2 * _ - 2 * _ - 2 * C.a j p * _ + (-_ + _ - _) =
    2 * _ + -(2 * _) + -(2 * (C.a j p * _)) + (-(2 * _) - _ + (_ - _))
  ring!

/-- **Lemma** `st:fd171-1:frame`. In a Ricci flat maximal setting with a Coulomb frame, the
commutator `[□,e_j] A_l` is the divergence of the displayed flux, a smooth matrix with at most 788
products from the non-divergence table and bound four, and a smooth matrix with at most eighteen
generators from `𝒫` and bound two. The flux has three products and bound two. -/
theorem frame_commutator_lists (hv : C.metric.Vacuum) (hc : C.Coulomb) (j l : Fin 3) :
    (∀ s, MatrixLists (C.family divergence) 3 2 (commutatorFlux C s j l)) ∧
    ∃ N P : M → Mat, (∀ α β, SmoothScalar I fun p => N p α β) ∧
      (∀ α β, SmoothScalar I fun p => P p α β) ∧ MatrixLists (C.family source) 788 4 N ∧
      MatrixLists (nullProducts C) 18 2 P ∧
      ∀ p, matrix (operatorComm C.box (D I (C.e j.succ))) (C.A l.succ) p =
        ∑ s : Fin 3, matrix (D I (C.e s.succ)) (commutatorFlux C s j l) p + N p + P p := by
  obtain ⟨N,P,hN,hP,h⟩ := frame_expansion (C.algebra_vacuum hv) (C.algebra_coulomb hc)
    (electric_selection C hv) j l
  refine ⟨fun s => ?_,fun p => evm I p N,fun p => evm I p P,smooth_evm N,smooth_evm P,
    matrixLists_of_algebra C hN,nullMatrix_of_algebra C hP,fun p => ?_⟩
  · simpa only [evm_frameFlux] using matrixLists_of_algebra C (frameFlux_list C.algebra s j l)
  · rw [evm_frameCommutator C hv,h,map_add,map_add,map_sum]
    simp only [C.evm_d,evm_frameFlux]

end Setting

end Curvature.Recovery
