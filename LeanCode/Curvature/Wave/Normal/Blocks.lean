import Curvature.Analysis.MatrixEstimates
import Curvature.Wave.CoordinateMetric
import Curvature.Wave.System.Speed
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Blocks of the first-order normal wave system

For `st:fd160-1:normal-system`. The entries `(u,P,Q)` have the indices `0`, `1` and `k+2`. The
mass block is `diag(1,μ,h)`, the j-th flux block pairs P with row j of `-h`, and the lower block
is nonzero only in the rows of u and P. The bounds use Cauchy–Schwarz in the h-form.
-/

open Matrix Set
open scoped RealInnerProductSpace
noncomputable section

namespace Curvature.Wave.Normal

open CoordinateMetric (Mat)

/-- The block `diag(1,μ,h)`. -/
def mass (m : ℝ) (H : Mat 3) : Mat 5 := fun a b =>
  Fin.cases (Fin.cases 1 (fun _ => 0) b) (fun a => Fin.cases
    (Fin.cases 0 (fun b => Fin.cases m (fun _ => 0) b) b)
    (fun j => Fin.cases 0 (fun b => Fin.cases 0 (fun k => H j k) b) b) a) a

/-- The block with entries `-w_k` in the positions `(P,Q_k)` and `(Q_k,P)`. -/
def flux (w : Fin 3 → ℝ) : Mat 5 := fun a b =>
  Fin.cases 0 (fun a => Fin.cases
    (Fin.cases 0 (fun b => Fin.cases 0 (fun k => -w k) b) b)
    (fun j => Fin.cases 0 (fun b => Fin.cases (-w j) (fun _ => 0) b) b) a) a

/-- The block `(u,P,Q) ↦ (-P, mP - D·Q, 0)`. -/
def low (m : ℝ) (D : Fin 3 → ℝ) : Mat 5 := fun a b =>
  Fin.cases (Fin.cases 0 (fun b => Fin.cases (-1) (fun _ => 0) b) b) (fun a => Fin.cases
    (Fin.cases 0 (fun b => Fin.cases m (fun k => -D k) b) b) (fun _ => 0) a) a

theorem sum_five {M : Type*} [AddCommMonoid M] (f : Fin 5 → M) :
    ∑ b, f b = f 0 + (f 1 + ∑ k : Fin 3, f k.succ.succ) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  rfl

theorem mulVec_five (A : Mat 5) (U : Fin 5 → ℝ) (a : Fin 5) : (A *ᵥ U) a =
    A a 0 * U 0 + (A a 1 * U 1 + ∑ k : Fin 3, A a k.succ.succ * U k.succ.succ) :=
  sum_five fun b => A a b * U b

section Entries

variable (m : ℝ) (H : Mat 3) (w D : Fin 3 → ℝ) (U : Fin 5 → ℝ) (j k : Fin 3)

theorem mass_mulVec : (mass m H *ᵥ U) 0 = U 0 ∧ (mass m H *ᵥ U) 1 = m * U 1 ∧
    ∀ j : Fin 3, (mass m H *ᵥ U) j.succ.succ = ∑ k, H j k * U k.succ.succ := by
  refine ⟨?_,?_,fun j => ?_⟩
  · rw [mulVec_five]
    change 1 * U 0 + (0 * U 1 + ∑ k : Fin 3, 0 * U k.succ.succ) = _
    simp
  · rw [mulVec_five]
    change 0 * U 0 + (m * U 1 + ∑ k : Fin 3, 0 * U k.succ.succ) = _
    simp
  · rw [mulVec_five]
    change 0 * U 0 + (0 * U 1 + ∑ k : Fin 3, H j k * U k.succ.succ) = _
    simp

theorem flux_mulVec : (flux w *ᵥ U) 0 = 0 ∧ (flux w *ᵥ U) 1 = -∑ k, w k * U k.succ.succ ∧
    ∀ j : Fin 3, (flux w *ᵥ U) j.succ.succ = -(w j * U 1) := by
  refine ⟨?_,?_,fun j => ?_⟩
  · rw [mulVec_five]
    change 0 * U 0 + (0 * U 1 + ∑ k : Fin 3, 0 * U k.succ.succ) = _
    simp
  · rw [mulVec_five]
    change 0 * U 0 + (0 * U 1 + ∑ k : Fin 3, -w k * U k.succ.succ) = _
    simp
  · rw [mulVec_five]
    change 0 * U 0 + (-w j * U 1 + ∑ k : Fin 3, 0 * U k.succ.succ) = _
    simp

theorem low_mulVec : (low m D *ᵥ U) 0 = -U 1 ∧
    (low m D *ᵥ U) 1 = m * U 1 - ∑ k, D k * U k.succ.succ ∧
    ∀ j : Fin 3, (low m D *ᵥ U) j.succ.succ = 0 := by
  refine ⟨?_,?_,fun j => ?_⟩
  · rw [mulVec_five]
    change 0 * U 0 + (-1 * U 1 + ∑ k : Fin 3, 0 * U k.succ.succ) = _
    simp
  · rw [mulVec_five]
    change 0 * U 0 + (m * U 1 + ∑ k : Fin 3, -D k * U k.succ.succ) = _
    simp [sub_eq_add_neg]
  · rw [mulVec_five]
    change 0 * U 0 + (0 * U 1 + ∑ k : Fin 3, 0 * U k.succ.succ) = _
    simp

variable {m H w}

theorem mass_symm (h : H.IsSymm) : (mass m H).IsSymm := by
  refine Matrix.IsSymm.ext fun a b => ?_
  refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun j => ?_) a) a <;>
    refine Fin.cases ?_ (fun b => Fin.cases ?_ (fun k => ?_) b) b <;> first
      | rfl
      | exact h.apply _ _

theorem flux_symm : (flux w).IsSymm := by
  refine Matrix.IsSymm.ext fun a b => ?_
  refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun j => ?_) a) a <;>
    refine Fin.cases ?_ (fun b => Fin.cases ?_ (fun k => ?_) b) b <;> rfl

end Entries

section Forms

variable {m M : ℝ} {H : Mat 3} {w : Fin 3 → ℝ} (U : Eucl 5)

/-- The entries `Q` of a vector `(u,P,Q)`. -/
def tail (U : Eucl 5) : Eucl 3 := WithLp.toLp 2 fun k => U k.succ.succ

theorem norm_split : ‖U‖ ^ 2 = U 0 ^ 2 + (U 1 ^ 2 + ‖tail U‖ ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,sum_five]
  rfl

theorem operator_form {q : ℕ} (A : Mat q) (U : Eucl q) :
    ⟪U,euclideanOperator A U⟫ = ∑ a, U a * (A *ᵥ U.ofLp) a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact mul_comm _ _

theorem mass_form : ⟪U,euclideanOperator (mass m H) U⟫ =
    U 0 ^ 2 + (m * U 1 ^ 2 + (tail U).ofLp ⬝ᵥ H *ᵥ (tail U).ofLp) := by
  obtain ⟨h₀,h₁,h₂⟩ := mass_mulVec m H U.ofLp
  rw [operator_form,sum_five,h₀,h₁]
  simp only [h₂]
  change U 0 * U 0 + (U 1 * (m * U 1) + (tail U).ofLp ⬝ᵥ H *ᵥ (tail U).ofLp) = _
  ring

theorem flux_form : ⟪U,euclideanOperator (flux w) U⟫ = -(2 * (U 1 * (w ⬝ᵥ (tail U).ofLp))) := by
  obtain ⟨h₀,h₁,h₂⟩ := flux_mulVec w U.ofLp
  rw [operator_form,sum_five,h₀,h₁]
  simp only [h₂]
  have h : ∑ k : Fin 3, U k.succ.succ * -(w k * U 1) = -(U 1 * (w ⬝ᵥ (tail U).ofLp)) := by
    rw [dotProduct,Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    change U k.succ.succ * -(w k * U 1) = -(U 1 * (w k * U k.succ.succ))
    ring
  rw [h]
  change U 0 * 0 + (U 1 * -(w ⬝ᵥ (tail U).ofLp) + _) = _
  ring

/-- Cauchy–Schwarz for a nonnegative symmetric matrix. -/
theorem form_cs {d : ℕ} {H : Mat d} (hs : H.IsSymm) (hp : ∀ v, 0 ≤ v ⬝ᵥ H *ᵥ v)
    (u v : Fin d → ℝ) : (u ⬝ᵥ H *ᵥ v) ^ 2 ≤ (u ⬝ᵥ H *ᵥ u) * (v ⬝ᵥ H *ᵥ v) := by
  have he (x y : Fin d → ℝ) : Matrix.toBilin' H x y = x ⬝ᵥ H *ᵥ y := Matrix.toBilin'_apply' H x y
  have h := LinearMap.BilinForm.apply_sq_le_of_symm (Matrix.toBilin' H)
    (fun x => by rw [he]; exact hp x)
    ⟨fun x y => (Matrix.isSymm_toBilin'_iff_isSymm.mpr hs).eq x y⟩ u v
  simpa only [he] using h

/-- The image of a unit vector under a symmetric matrix between 0 and M. -/
theorem row_bound {d : ℕ} {H : Mat d} (hs : H.IsSymm) (hp : ∀ v, 0 ≤ v ⬝ᵥ H *ᵥ v) (hM : 0 ≤ M)
    (hu : ∀ v : Eucl d, v.ofLp ⬝ᵥ H *ᵥ v.ofLp ≤ M * ‖v‖ ^ 2) (v : Eucl d) :
    ‖euclideanOperator H v‖ ≤ M * ‖v‖ := by
  set z := euclideanOperator H v
  have h := form_cs hs hp z.ofLp v.ofLp
  have he : z.ofLp ⬝ᵥ H *ᵥ v.ofLp = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    rfl
  rw [he] at h
  have h₂ : (‖z‖ ^ 2) ^ 2 ≤ (M * ‖z‖ * ‖v‖) ^ 2 := by
    refine h.trans ((mul_le_mul (hu z) (hu v) (hp _) (by positivity)).trans_eq ?_)
    ring
  have h₃ := abs_le_of_sq_le_sq' h₂ (by positivity)
  by_cases hz : ‖z‖ = 0
  · rw [hz]
    positivity
  · refine le_of_mul_le_mul_left ?_ (lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz))
    calc ‖z‖ * ‖z‖ = ‖z‖ ^ 2 := (sq _).symm
      _ ≤ M * ‖z‖ * ‖v‖ := h₃.2
      _ = _ := by ring

/-- The operator norm of a flux block is at most the length of its row. -/
theorem flux_norm {r : ℝ} (hr : 0 ≤ r) (hw : ∑ k, w k ^ 2 ≤ r ^ 2) :
    ‖euclideanOperator (flux w)‖ ≤ r := by
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun U => ?_
  obtain ⟨h₀,h₁,h₂⟩ := flux_mulVec w U.ofLp
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have hc : (∑ k, w k * U k.succ.succ) ^ 2 ≤ (∑ k, w k ^ 2) * ‖tail U‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have he : ‖euclideanOperator (flux w) U‖ ^ 2 =
      (∑ k, w k * U k.succ.succ) ^ 2 + (∑ k, w k ^ 2) * U 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,sum_five]
    change (flux w *ᵥ U.ofLp) 0 ^ 2 + ((flux w *ᵥ U.ofLp) 1 ^ 2 +
      ∑ k : Fin 3, (flux w *ᵥ U.ofLp) k.succ.succ ^ 2) = _
    simp only [h₀,h₁,h₂]
    rw [Finset.sum_mul,neg_sq]
    simp only [neg_sq,mul_pow]
    ring
  have hq := sq_nonneg (U 0)
  rw [he,mul_pow,norm_split U]
  have h₃ : (∑ k, w k ^ 2) * ‖tail U‖ ^ 2 ≤ r ^ 2 * ‖tail U‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hw (sq_nonneg _)
  have h₄ : (∑ k, w k ^ 2) * U 1 ^ 2 ≤ r ^ 2 * U 1 ^ 2 :=
    mul_le_mul_of_nonneg_right hw (sq_nonneg _)
  nlinarith [mul_nonneg (sq_nonneg r) hq]

/-- The weighted inequality `2|P||w·Q| ≤ s(μP² + QᵀhQ)`, when `(w·Q)² ≤ s²μ QᵀhQ`. -/
theorem flux_speed {P c s q : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m) (hq : 0 ≤ q)
    (h : c ^ 2 ≤ s ^ 2 * m * q) : |2 * (P * c)| ≤ s * (m * P ^ 2 + q) := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hs (add_nonneg (mul_nonneg hm (sq_nonneg _)) hq))
  have h₁ := mul_le_mul_of_nonneg_left h (sq_nonneg P)
  have h₂ := mul_nonneg (sq_nonneg s) (sq_nonneg (m * P ^ 2 - q))
  nlinarith

end Forms
end Curvature.Wave.Normal
