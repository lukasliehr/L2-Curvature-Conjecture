import Curvature.Connection.Cartan.Bracket
import Curvature.Connection.Equations.Bracket
import Curvature.Connection.Equations.Derivation

/-!
# Curl of the second principal term

Lemma `st:connection:curl`. The product rule for the finite matrix products leaves the commutator
`[A_l,(e_i e_j - e_j e_i) A_l]`. The scalar action of the bracket and the spatial structure
coefficients turn it into `[A_l,C_{ij}^p e_p A_l]`.
-/

open Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H}

/-- A matrix function with smooth entries. -/
def SmoothMatrix (I : ModelWithCorners ℝ E H) (U : M → Mat) : Prop :=
  ∀ i j, SmoothScalar I fun p => U p i j

section Rules

variable {X : ∀ p : M, TangentSpace I p} {U V : M → Mat}

theorem SmoothMatrix.mul (hU : SmoothMatrix I U) (hV : SmoothMatrix I V) :
    SmoothMatrix I fun p => U p * V p := fun i j => by
  simp only [Matrix.mul_apply]
  exact SmoothScalar.sum _ fun k => (hU i k).mul (hV k j)

theorem SmoothMatrix.sub (hU : SmoothMatrix I U) (hV : SmoothMatrix I V) :
    SmoothMatrix I fun p => U p - V p := fun i j => (hU i j).sub (hV i j)

theorem SmoothMatrix.comm (hU : SmoothMatrix I U) (hV : SmoothMatrix I V) :
    SmoothMatrix I fun p => Connection.comm (U p) (V p) := (hU.mul hV).sub (hV.mul hU)

variable [IsManifold I 1 M]

theorem matrix_action_mul (hU : SmoothMatrix I U) (hV : SmoothMatrix I V) (p : M) :
    matrix (D I X) (fun q => U q * V q) p =
      matrix (D I X) U p * V p + U p * matrix (D I X) V p := by
  ext i j
  have h := action_linear (X := X) Finset.univ (fun _ : Fin 4 => (1:ℝ))
    (fun k => (hU i k).mul (hV k j)) p
  simp only [one_mul] at h
  refine h.trans ?_
  rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => action_mul (hU i k) (hV k j) p

theorem matrix_action_sub (hU : SmoothMatrix I U) (hV : SmoothMatrix I V) (p : M) :
    matrix (D I X) (fun q => U q - V q) p = matrix (D I X) U p - matrix (D I X) V p := by
  ext i j
  have h := action_add (X := X) (hU i j) ((SmoothScalar.constant (-1)).mul (hV i j)) p
  rw [action_smul (hV i j)] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg (fun f => D I X f p) (funext fun q => by
      change U q i j - V q i j = U q i j + -1 * V q i j
      ring)
  · rw [Matrix.sub_apply]
    simp only [matrix,Matrix.of_apply]
    ring

theorem matrix_action_comm (hU : SmoothMatrix I U) (hV : SmoothMatrix I V) (p : M) :
    matrix (D I X) (fun q => comm (U q) (V q)) p =
      comm (matrix (D I X) U p) (V p) + comm (U p) (matrix (D I X) V p) := by
  refine (matrix_action_sub (hU.mul hV) (hV.mul hU) p).trans ?_
  rw [matrix_action_mul hU hV,matrix_action_mul hV hU,comm,comm]
  abel

end Rules

namespace Setting

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    (C : Setting I g t)

/-- The entrywise frame derivative `e_μ U` of a matrix function. -/
abbrev dMat (μ : Fin 4) (U : M → Mat) (p : M) : Mat := matrix (D I (C.e μ)) U p

variable {U : M → Mat}

theorem smoothMatrix_A (μ : Fin 4) : SmoothMatrix I (C.A μ) := fun i j => C.smooth_A μ i j

theorem smoothMatrix_d (hU : SmoothMatrix I U) (μ : Fin 4) : SmoothMatrix I (C.dMat μ U) :=
  fun i j => (hU i j).directional (C.smooth μ)

/-- The scalar bracket action on the entries, `(e_μ e_ν - e_ν e_μ) U = C_{μν}^λ e_λ U`. -/
theorem frame_commutator (hU : SmoothMatrix I U) (μ ν : Fin 4) (p : M) :
    C.dMat μ (C.dMat ν U) p - C.dMat ν (C.dMat μ U) p =
      ∑ l, C.structureCoeff μ ν l p • C.dMat l U p := by
  ext i j
  have h : mvfderiv I (fun q => U q i j) p (bracket C.metric.toSmoothMetric (C.e μ) (C.e ν) p) =
      operatorComm (D I (C.e μ)) (D I (C.e ν)) (fun q => U q i j) p :=
    bracket_action C.metric.toSmoothMetric (C.smooth μ) (C.smooth ν) (hU i j) p
  rw [C.bracket_frame,map_sum] at h
  simp only [map_smul,smul_eq_mul] at h
  rw [Matrix.sum_apply]
  exact h.symm

/-- The coefficients `C_{ij}^p` of the spatial bracket act without a normal component. -/
theorem spatial_action_commutator (hU : SmoothMatrix I U) (i j : Fin 3) (p : M) :
    C.dMat i.succ (C.dMat j.succ U) p - C.dMat j.succ (C.dMat i.succ U) p =
      ∑ l : Fin 3, (C.r i p l j - C.r j p l i) • C.dMat l.succ U p := by
  rw [C.frame_commutator hU,Fin.sum_univ_succ,(C.spatial_structure i j p).1,zero_smul,zero_add]
  simp_rw [(C.spatial_structure i j p).2]

/-- The identity before the sum over `l`, for any smooth matrix function. -/
theorem curl_comm (hU : SmoothMatrix I U) (i j : Fin 3) (p : M) :
    C.dMat i.succ (fun q => comm (U q) (C.dMat j.succ U q)) p -
        C.dMat j.succ (fun q => comm (U q) (C.dMat i.succ U q)) p =
      comm (C.dMat i.succ U p) (C.dMat j.succ U p) -
        comm (C.dMat j.succ U p) (C.dMat i.succ U p) +
        comm (U p) (∑ l : Fin 3, (C.r i p l j - C.r j p l i) • C.dMat l.succ U p) := by
  have h (a b : Fin 4) : C.dMat a (fun q => comm (U q) (C.dMat b U q)) p =
      comm (C.dMat a U p) (C.dMat b U p) + comm (U p) (C.dMat a (C.dMat b U) p) :=
    matrix_action_comm hU (C.smoothMatrix_d hU b) p
  rw [← C.spatial_action_commutator hU,h,h]
  simp only [comm,mul_sub,sub_mul]
  abel

/-- **Lemma `st:connection:curl`.** Here `C_{ij}^p = r_i^p_j - r_j^p_i` and `C_{ij}^0 = 0` are the
coefficients of the bracket `[e_i,e_j]`, and all the matrix functions are smooth. -/
theorem curl_second (i j : Fin 3) :
    (∀ p, C.structureCoeff i.succ j.succ 0 p = 0 ∧
      ∀ k : Fin 3, C.structureCoeff i.succ j.succ k.succ p = C.r i p k j - C.r j p k i) ∧
    (∀ p, (∑ l : Fin 3, C.dMat i.succ (fun q => comm (C.A l.succ q) (C.dMat j.succ (C.A l.succ) q))
          p) - ∑ l : Fin 3, C.dMat j.succ
            (fun q => comm (C.A l.succ q) (C.dMat i.succ (C.A l.succ) q)) p =
      (∑ l : Fin 3, comm (C.dMat i.succ (C.A l.succ) p) (C.dMat j.succ (C.A l.succ) p)) -
        (∑ l : Fin 3, comm (C.dMat j.succ (C.A l.succ) p) (C.dMat i.succ (C.A l.succ) p)) +
        ∑ l : Fin 3, comm (C.A l.succ p)
          (∑ k : Fin 4, C.structureCoeff i.succ j.succ k p • C.dMat k (C.A l.succ) p)) ∧
    ∀ l : Fin 3,
      SmoothMatrix I (C.dMat i.succ fun q => comm (C.A l.succ q) (C.dMat j.succ (C.A l.succ) q)) ∧
      SmoothMatrix I (fun p => comm (C.dMat i.succ (C.A l.succ) p) (C.dMat j.succ (C.A l.succ) p)) ∧
      SmoothMatrix I fun p => comm (C.A l.succ p)
        (∑ k : Fin 4, C.structureCoeff i.succ j.succ k p • C.dMat k (C.A l.succ) p) := by
  have hA (l : Fin 3) := C.smoothMatrix_A l.succ
  refine ⟨C.spatial_structure i j,fun p => ?_,fun l => ⟨?_,?_,?_⟩⟩
  · rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => (C.curl_comm (hA l) i j p).trans ?_
    rw [← C.spatial_action_commutator (hA l),C.frame_commutator (hA l)]
  · exact C.smoothMatrix_d ((hA l).comm (C.smoothMatrix_d (hA l) _)) _
  · exact (C.smoothMatrix_d (hA l) _).comm (C.smoothMatrix_d (hA l) _)
  · refine (hA l).comm fun u v => ?_
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact SmoothScalar.sum _ fun k =>
      (C.smooth_structureCoeff _ _ k).mul (C.smoothMatrix_d (hA l) k u v)

end Setting

end Curvature.Connection
