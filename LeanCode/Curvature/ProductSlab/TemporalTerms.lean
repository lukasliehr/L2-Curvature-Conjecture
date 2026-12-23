import Curvature.Connection.Equations.LapseValues
import Curvature.ProductSlab.Bracket
import Curvature.ProductSlab.Quadratic

/-!
# Pointwise bounds of the first-order commutator terms

For `st:fd156-1:other-commutator`. The array `Ta` is the boost part of `TA₀`, and each column of
`Tq` consists of distinct independent entries of `TA₀` up to signs. The acceleration identity
`Ta_i = n⁻¹ e_i(Tn) + ∑ (k_ij + q_ji) a_j` gives a second bound of `Ta`. The quadratic term is a
column of the matrix R paired with the full derivative.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Atoms (arraySq connection spatialConnectionSq)
open Connection (D Mat lower rot matrix upperSquares sign)
open scoped Matrix.Norms.L2Operator

/-- A column of a skew matrix consists of distinct independent entries up to signs. -/
theorem skew_column {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.transpose = -B) (i : Fin d) :
    ∑ m, B m i ^ 2 ≤ upperSum B := by
  classical
  have h := skew_action hB (Pi.single i 1)
  have h₁ (j : Fin d) : ∑ l, B l j * (Pi.single i 1 : Fin d → ℝ) l = B i j := by
    simp [Pi.single_apply]
  have h₂ : ∑ l, (Pi.single i 1 : Fin d → ℝ) l ^ 2 = 1 := by simp [Pi.single_apply]
  simp only [h₁,h₂,mul_one] at h
  refine (Finset.sum_congr rfl fun m _ => ?_).trans_le h
  rw [skew_entry hB i m,neg_sq]

/-- The pairing of a column of a matrix with a vector. -/
theorem column_pairing {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (v : Fin n → ℝ) :
    |∑ l, B l i * v l| ≤ ‖B‖ * √(∑ l, v l ^ 2) := by
  classical
  have h := Matrix.l2_opNorm_mulVec B (EuclideanSpace.single i (1:ℝ))
  have h₁ : √(∑ l, B l i ^ 2) ≤ ‖B‖ := by
    rw [PiLp.norm_single,norm_one,mul_one,EuclideanSpace.norm_eq] at h
    refine le_trans (le_of_eq (congrArg Real.sqrt (Finset.sum_congr rfl fun l _ => ?_))) h
    rw [Real.norm_eq_abs,sq_abs]
    refine congrArg (· ^ 2) ?_
    change B l i = Matrix.mulVec B (EuclideanSpace.single i (1:ℝ)).ofLp l
    simp [Matrix.mulVec,dotProduct]
  exact (dot_le _ _).trans (mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg _))

section Pointwise

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    (C : Connection.Setting I g t) {f : M → ℝ} (p : M)

/-- The length `|Ta|`. -/
def accLen (p : M) : ℝ := √(∑ i, C.T (C.a i) p ^ 2)

/-- The length `|df| + |Tf|` of the full derivative. -/
def fullLen (f : M → ℝ) (p : M) : ℝ := gradLen C f p + timeLen C f p

/-- The normal derivative of the independent entries of `A₀`. -/
theorem temporalTime_split : upperSquares (matrix (D I (C.e 0)) (connection C 0) p) =
    ∑ i, C.T (C.a i) p ^ 2 + upperSum (Matrix.of fun m i => C.T (fun q => C.q q m i) p) := by
  have hd (α γ : Fin 4) : D I (C.e 0) (fun q => connection C 0 q α γ) p =
      sign α * D I (C.e 0) (fun q => C.A 0 q α γ) p := by
    have h := congrArg (fun L => L (C.e 0 p)) (mvfderiv_fun_mul
      ((SmoothScalar.constant (I := I) (M := M) (sign α)).mdifferentiable p)
      ((C.smooth_A 0 α γ).mdifferentiable p))
    refine h.trans ?_
    rw [add_apply,smul_apply,smul_apply,mvfderiv_const,zero_apply,smul_zero,add_zero]
    rfl
  have h₁ : matrix (D I (C.e 0)) (connection C 0) p = lower (matrix (D I (C.e 0)) (C.A 0) p) := by
    ext α γ
    exact hd α γ
  rw [h₁,upperSquares_split]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
  have ha : (fun q => C.A 0 q 0 i.succ) = C.a i := funext fun q => (C.temporal_boost i q).1
  change (sign 0 * D I (C.e 0) (fun q => C.A 0 q 0 i.succ) p) ^ 2 = _
  rw [ha,Connection.sign_zero,neg_one_mul,neg_sq]
  rfl

theorem time_skew : (Matrix.of fun m i => C.T (fun q => C.q q m i) p).transpose =
    -Matrix.of fun m i => C.T (fun q => C.q q m i) p := by
  ext i m
  have h : (fun q => C.q q m i) = fun q => -C.q q i m := funext fun q => by
    have h := congrFun (congrFun (rotation_skew C (C.e 0 q)) i) m
    exact h
  change C.T (fun q => C.q q m i) p = -C.T (fun q => C.q q i m) p
  rw [h]
  have h' : mvfderiv I (fun q => -C.q q i m) p = -mvfderiv I (fun q => C.q q i m) p :=
    mvfderiv_fun_neg
  exact DFunLike.congr_fun h' (C.e 0 p)

/-- The array `Ta` is part of `TA₀`. -/
theorem accLen_le : accLen C p ≤ temporalTimeLen C p := by
  refine Real.sqrt_le_sqrt ?_
  rw [temporalTime_split]
  exact le_add_of_nonneg_right (upperSum_nonneg _)

/-- Each column of `Tq` is part of `TA₀`. -/
theorem time_column (i : Fin 3) :
    √(∑ m, C.T (fun q => C.q q m i) p ^ 2) ≤ temporalTimeLen C p := by
  refine Real.sqrt_le_sqrt ?_
  rw [temporalTime_split]
  exact (skew_column (time_skew C p) i).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The bound of `Ta` by the acceleration identity. -/
theorem accLen_split : accLen C p ≤ |(lapse I g t p)⁻¹| * gradLen C (C.T (lapse I g t)) p +
    (spatialLen C p + temporalLen C p) * lapseLen C p := by
  have h (i : Fin 3) : C.T (C.a i) p = (lapse I g t p)⁻¹ * C.d (C.T (lapse I g t)) p i +
      ∑ j, (C.k i j p + C.q p j i) * C.a j p := C.T_acceleration i p
  simp only [accLen,h]
  refine (length_add_le _ _).trans (add_le_add (le_of_eq ?_) (coefficient_action C p _))
  rw [length_smul]
  rfl

/-- The first-order terms `Q_i` of the commutator. -/
def otherTerm (f : M → ℝ) (i : Fin 3) (p : M) : ℝ :=
  -C.T (C.a i) p * C.T f p - ∑ m, C.T (fun q => C.q q m i) p * C.d f p m +
    ∑ l : Fin 4, quadraticMatrix C p l i.succ * D I (C.e l) f p

theorem full_length : √(∑ l : Fin 4, D I (C.e l) f p ^ 2) ≤ fullLen C f p := by
  have h : ∑ l : Fin 4, D I (C.e l) f p ^ 2 = C.T f p ^ 2 + arraySq (C.d f p) :=
    Fin.sum_univ_succ _
  have h₁ := arraySq_nonneg (C.d f p)
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _),?_⟩
  rw [h,fullLen,gradLen,timeLen]
  nlinarith [Real.sq_sqrt h₁,sq_abs (C.T f p),mul_nonneg (Real.sqrt_nonneg (arraySq (C.d f p)))
    (abs_nonneg (C.T f p))]

/-- The pointwise bound of the first-order terms. -/
theorem otherTerm_le (hR : ‖quadraticMatrix C p‖ ≤ 4 * (spatialLen C p + temporalLen C p) ^ 2)
    (i : Fin 3) : |otherTerm C f i p| ≤ accLen C p * timeLen C f p +
      temporalTimeLen C p * gradLen C f p +
        4 * (spatialLen C p + temporalLen C p) ^ 2 * fullLen C f p := by
  have h₁ : |-C.T (C.a i) p * C.T f p| ≤ accLen C p * timeLen C f p := by
    rw [abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_right (abs_le_length (fun i => C.T (C.a i) p) i) (abs_nonneg _)
  have h₂ : |∑ m, C.T (fun q => C.q q m i) p * C.d f p m| ≤
      temporalTimeLen C p * gradLen C f p :=
    (dot_le _ _).trans (mul_le_mul_of_nonneg_right (time_column C p i) (Real.sqrt_nonneg _))
  have h₃ : |∑ l : Fin 4, quadraticMatrix C p l i.succ * D I (C.e l) f p| ≤
      4 * (spatialLen C p + temporalLen C p) ^ 2 * fullLen C f p :=
    (column_pairing _ _ _).trans
      (mul_le_mul hR (full_length C p) (Real.sqrt_nonneg _) (by positivity))
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h₁ h₂)) h₃)

end Pointwise
end Curvature.ProductSlab
