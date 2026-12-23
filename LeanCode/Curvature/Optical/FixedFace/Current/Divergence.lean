import Mathlib.Algebra.Order.Chebyshev
import Curvature.Optical.FixedFace.Current.Estimate

/-!
# The divergence of the framed current up to the faces

For `st:fd109-1:cutoff-flux` and `st:fd109-1:cylinder-energy`. The array estimate holds at every
point of a domain with faces, for the current of a smooth array with smooth skew coefficients.
A scalar factor `m` changes the derivative by `dm ⊗ f` and multiplies the current by `m²`.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.FixedFace

open Chart (Form)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {h : E → Form E} {D : Set E} {e : Fin 3 → E → E} {θ : Fin 3 → Fin 3 → Fin 3 → E → ℝ}
  {f : Fin 3 → Fin 3 → E → ℝ} {z : E}

/-- The square length of the array. -/
def arraySq (f : Fin 3 → Fin 3 → E → ℝ) (z : E) : ℝ := ∑ j, ∑ a, f j a z ^ 2

/-- The square length of a derivative array. -/
def tripleSq (P : Fin 3 → Fin 3 → Fin 3 → E → ℝ) (z : E) : ℝ := ∑ i, ∑ j, ∑ a, P i j a z ^ 2

/-- The square length of the alternating part in the base slots. -/
def curlSq (P : Fin 3 → Fin 3 → Fin 3 → E → ℝ) (z : E) : ℝ :=
  ∑ i, ∑ j, ∑ a, (P i j a z - P j i a z) ^ 2

/-- The square length of the trace over the base slots. -/
def traceSq (P : Fin 3 → Fin 3 → Fin 3 → E → ℝ) (z : E) : ℝ := ∑ a, (∑ i, P i i a z) ^ 2

/-- The square length of a curvature array. -/
def curvatureSq (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → E → ℝ) (z : E) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, R i j l k z ^ 2

theorem smooth_deriv {u : E → ℝ} (hu : ContDiffOn ℝ ∞ u D) (hz : z ∈ D) :
    HasFDerivWithinAt u (fderivWithin ℝ u D z) D z :=
  ((hu z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt

namespace FaceFrame

variable (F : FaceFrame h D e)

include F

theorem firstArray_smooth (hθ : ∀ i l j, ContDiffOn ℝ ∞ (θ i l j) D)
    (hf : ∀ j a, ContDiffOn ℝ ∞ (f j a) D) (i j a : Fin 3) :
    ContDiffOn ℝ ∞ (firstArray D e θ f i j a) D :=
  ((F.along_smooth (hf j a) i).sub (ContDiffOn.sum fun l _ => (hθ i l j).mul (hf l a))).sub
    (ContDiffOn.sum fun l _ => (hθ i l a).mul (hf j l))

theorem currentArray_smooth (hθ : ∀ i l j, ContDiffOn ℝ ∞ (θ i l j) D)
    (hf : ∀ j a, ContDiffOn ℝ ∞ (f j a) D) (i : Fin 3) :
    ContDiffOn ℝ ∞ (currentArray D e θ f i) D :=
  ContDiffOn.sum fun j _ => ContDiffOn.sum fun a _ =>
    ((hf j a).mul (F.firstArray_smooth hθ hf j i a)).sub
      ((hf i a).mul (F.firstArray_smooth hθ hf j j a))

theorem along_first (hθ : ∀ i l j, ContDiffOn ℝ ∞ (θ i l j) D)
    (hf : ∀ j a, ContDiffOn ℝ ∞ (f j a) D) (hz : z ∈ D) (i j k a : Fin 3) :
    along D e (firstArray D e θ f j k a) i z =
      Arrays.dP (fun i l j => θ i l j z) (fun j a => f j a z) (fun l k a => along D e (f k a) l z)
        (fun i j k a => along D e (along D e (f k a) j) i z)
        (fun i j l k => along D e (θ j l k) i z) i j k a := by
  have hd := (((smooth_deriv (F.along_smooth (hf k a) j) hz).sub
    (HasFDerivWithinAt.fun_sum fun l (_ : l ∈ Finset.univ) =>
      (smooth_deriv (hθ j l k) hz).mul (smooth_deriv (hf l a) hz))).sub
    (HasFDerivWithinAt.fun_sum fun l (_ : l ∈ Finset.univ) =>
      (smooth_deriv (hθ j l a) hz).mul (smooth_deriv (hf k l) hz))).fderivWithin (F.unique z hz)
  refine (DFunLike.congr_fun hd (e i z)).trans ?_
  simp only [sub_apply,sum_apply,add_apply,smul_apply,smul_eq_mul]
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun l _ => ?_))
    (Finset.sum_congr rfl fun l _ => ?_)
  · change θ j l k z * along D e (f l a) i z + f l a z * along D e (θ j l k) i z = _
    ring
  · change θ j l a z * along D e (f k l) i z + f k l z * along D e (θ j l a) i z = _
    ring

theorem along_current (hθ : ∀ i l j, ContDiffOn ℝ ∞ (θ i l j) D)
    (hf : ∀ j a, ContDiffOn ℝ ∞ (f j a) D) (hz : z ∈ D) (i m : Fin 3) :
    along D e (currentArray D e θ f m) i z = ∑ j, ∑ a,
      (along D e (f j a) i z * firstArray D e θ f j m a z +
          f j a z * along D e (firstArray D e θ f j m a) i z -
        (along D e (f m a) i z * firstArray D e θ f j j a z +
          f m a z * along D e (firstArray D e θ f j j a) i z)) := by
  have hP := F.firstArray_smooth hθ hf
  have hd := (HasFDerivWithinAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
    HasFDerivWithinAt.fun_sum fun a (_ : a ∈ Finset.univ) =>
      ((smooth_deriv (hf j a) hz).mul (smooth_deriv (hP j m a) hz)).sub
        ((smooth_deriv (hf m a) hz).mul (smooth_deriv (hP j j a) hz))).fderivWithin (F.unique z hz)
  refine (DFunLike.congr_fun hd (e i z)).trans ?_
  simp only [sum_apply,sub_apply,add_apply,smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  change f j a z * along D e (firstArray D e θ f j m a) i z +
    firstArray D e θ f j m a z * along D e (f j a) i z -
      (f m a z * along D e (firstArray D e θ f j j a) i z +
        firstArray D e θ f j j a z * along D e (f m a) i z) = _
  ring

variable [FiniteDimensional ℝ E]

/-- The divergence estimate of `st:ordinary:current` for the framed current. -/
theorem divergence_current (hθ : ∀ i l j, ContDiffOn ℝ ∞ (θ i l j) D)
    (hs : ∀ z ∈ D, ∀ i l j, θ i l j z = -θ i j l z) (hf : ∀ j a, ContDiffOn ℝ ∞ (f j a) D)
    (hz : z ∈ D) :
    |Chart.divergenceWithin h D (fun y => ∑ i, currentArray D e θ f i y • e i y) z -
      (tripleSq (firstArray D e θ f) z - 1/2 * curlSq (firstArray D e θ f) z -
        traceSq (firstArray D e θ f) z)| ≤
    36 * (2 * √(curvatureSq (curvatureArray h D e θ) z) * arraySq f z +
      √(∑ i, ∑ j, ∑ l, (θ i l j z - conn h D e i l j z) ^ 2) * √(arraySq f z) *
        √(tripleSq (firstArray D e θ f) z)) := by
  have hd (i : Fin 3) : DifferentiableWithinAt ℝ (currentArray D e θ f i) D z :=
    (F.currentArray_smooth hθ hf i z hz).differentiableWithinAt (by simp)
  have hsd (i j l k : Fin 3) : along D e (θ j l k) i z = -along D e (θ j k l) i z := by
    have H := (fderivWithin_congr (𝕜 := ℝ) (fun y hy => hs y hy j l k) (hs z hz j l k)).trans
      ((smooth_deriv (hθ j k l) hz).fun_neg.fderivWithin (F.unique z hz))
    exact DFunLike.congr_fun H (e i z)
  have H := Arrays.estimate (θ := fun i l j => θ i l j z) (w := fun i l j => conn h D e i l j z)
    (f := fun j a => f j a z) (df := fun l k a => along D e (f k a) l z)
    (dd := fun i j k a => along D e (along D e (f k a) j) i z)
    (dθ := fun i j l k => along D e (θ j l k) i z) (F.conn_skew hz) (hs z hz) hsd
    (fun i j k a => F.commute (hf k a) hz i j)
  rw [F.divergence hd hz]
  simp only [F.along_current hθ hf hz,F.along_first hθ hf hz]
  exact H

omit [FiniteDimensional ℝ E] in
/-- The derivative of a scalar multiple of the array. -/
theorem first_mul {m : E → ℝ} (hm : ContDiffOn ℝ ∞ m D) (hf : ∀ j a, ContDiffOn ℝ ∞ (f j a) D)
    (hz : z ∈ D) (i j a : Fin 3) :
    firstArray D e θ (fun j a y => m y * f j a y) i j a z =
      m z * firstArray D e θ f i j a z + along D e m i z * f j a z := by
  have hd := ((smooth_deriv hm hz).mul (smooth_deriv (hf j a) hz)).fderivWithin (F.unique z hz)
  have H : along D e (fun y => m y * f j a y) i z =
      m z * along D e (f j a) i z + f j a z * along D e m i z := DFunLike.congr_fun hd (e i z)
  rw [firstArray,firstArray,H]
  have h₁ : ∑ l, θ i l j z * (m z * f l a z) = m z * ∑ l, θ i l j z * f l a z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h₂ : ∑ l, θ i l a z * (m z * f j l z) = m z * ∑ l, θ i l a z * f j l z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h₁,h₂]
  ring

omit [FiniteDimensional ℝ E] in
/-- The current is quadratic in scalar factors, without derivatives of the factor. -/
theorem current_mul {m : E → ℝ} (hm : ContDiffOn ℝ ∞ m D) (hf : ∀ j a, ContDiffOn ℝ ∞ (f j a) D)
    (hz : z ∈ D) (i : Fin 3) :
    currentArray D e θ (fun j a y => m y * f j a y) i z = m z ^ 2 * currentArray D e θ f i z := by
  rw [currentArray,currentArray,Finset.mul_sum]
  simp only [F.first_mul hm hf hz,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  ring

end FaceFrame

omit [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tripleSq_nonneg (P : Fin 3 → Fin 3 → Fin 3 → E → ℝ) (z : E) : 0 ≤ tripleSq P z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem arraySq_nonneg (f : Fin 3 → Fin 3 → E → ℝ) (z : E) : 0 ≤ arraySq f z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem curlSq_le (P : Fin 3 → Fin 3 → Fin 3 → E → ℝ) (z : E) : curlSq P z ≤ 4 * tripleSq P z := by
  have h₁ : curlSq P z ≤ ∑ i, ∑ j, ∑ a, (2 * P i j a z ^ 2 + 2 * P j i a z ^ 2) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => by
      linarith only [sq_nonneg (P i j a z + P j i a z)]
  refine h₁.trans (le_of_eq ?_)
  have h₂ : ∑ i, ∑ j, ∑ a, 2 * P j i a z ^ 2 = 2 * tripleSq P z := by
    rw [Finset.sum_comm]
    simp only [tripleSq,Finset.mul_sum]
  have h₃ : ∑ i, ∑ j, ∑ a, 2 * P i j a z ^ 2 = 2 * tripleSq P z := by
    simp only [tripleSq,Finset.mul_sum]
  simp only [Finset.sum_add_distrib] at h₂ h₃ ⊢
  rw [h₂,h₃]
  ring

theorem traceSq_le (P : Fin 3 → Fin 3 → Fin 3 → E → ℝ) (z : E) :
    traceSq P z ≤ 3 * tripleSq P z := by
  have h₁ (a : Fin 3) : (∑ i, P i i a z) ^ 2 ≤ 3 * ∑ i, P i i a z ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => P i i a z)
  have h₂ : ∑ a, ∑ i, P i i a z ^ 2 ≤ tripleSq P z := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => Finset.single_le_sum
      (f := fun j => ∑ a, P i j a z ^ 2) (fun j _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  refine (Finset.sum_le_sum fun a _ => h₁ a).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h₂ (by norm_num)

/-- The square length of the derivative after a multiplier of size at most one. -/
theorem tripleSq_mul_le {P Q : Fin 3 → Fin 3 → Fin 3 → E → ℝ} {m : ℝ} {d : Fin 3 → ℝ}
    (hm : m ^ 2 ≤ 1) (H : ∀ i j a, Q i j a z = m * P i j a z + d i * f j a z) :
    tripleSq Q z ≤ 2 * tripleSq P z + 2 * (∑ i, d i ^ 2) * arraySq f z := by
  have h₁ : tripleSq Q z ≤ ∑ i, ∑ j, ∑ a, (2 * P i j a z ^ 2 + 2 * d i ^ 2 * f j a z ^ 2) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => by
      rw [H]
      have h₂ : m ^ 2 * P i j a z ^ 2 ≤ 1 * P i j a z ^ 2 :=
        mul_le_mul_of_nonneg_right hm (sq_nonneg _)
      linarith only [h₂,sq_nonneg (m * P i j a z - d i * f j a z)]
  have h₂ : ∑ i, ∑ j, ∑ a, 2 * P i j a z ^ 2 = 2 * tripleSq P z := by
    simp only [tripleSq,Finset.mul_sum]
  have h₃ : ∑ i, ∑ j, ∑ a, 2 * d i ^ 2 * f j a z ^ 2 = 2 * (∑ i, d i ^ 2) * arraySq f z := by
    simp only [arraySq,← Finset.mul_sum,← Finset.sum_mul]
  simp only [Finset.sum_add_distrib] at h₁ h₂ h₃ ⊢
  rwa [h₂,h₃] at h₁

end Curvature.Optical.FixedFace
