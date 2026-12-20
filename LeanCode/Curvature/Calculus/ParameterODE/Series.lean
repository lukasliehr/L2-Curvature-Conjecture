import Curvature.Calculus.ParameterODE.Solve

/-!
# Ordered iterated integrals on a closed interval

`st:fm043-1:parameter-ode`. Exponential conjugation gives summability
in operator norm. Applying to a constant path and then evaluating gives
the ordered integral recursion, including its initial term.
-/

open Filter Set Curvature.Optical Curvature.Parabolic Curvature.CurveIntegral
open scoped ContDiff Ring

noncomputable section

namespace Curvature.ParameterODE

variable {a b : ℝ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private theorem conjugate_geometric {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (L R T : V →L[ℝ] V) (hr : R * L = 1)
    (hc : ‖L * T * R‖ < 1) (e : V ≃L[ℝ] V) (heq : e.toContinuousLinearMap = 1 - T) :
    HasSum (fun n : ℕ => T ^ n) e.symm.toContinuousLinearMap := by
  let B := L * T * R
  let S := (1 + -B)⁻¹ʳ
  have hn : ‖-B‖ < 1 := (norm_neg B).trans_lt hc
  obtain ⟨hs, _, hi, _⟩ := Sobolev.neumann _ hn
  rw [neg_neg] at hs
  have hi' : (1 - B) * S = 1 := by rw [sub_eq_add_neg]; exact hi
  have he : (1 - T) * R = R * (1 - B) := by
    rw [sub_mul, one_mul, mul_sub, mul_one]
    dsimp only [B]
    rw [← mul_assoc, ← mul_assoc, hr, one_mul]
  have hid : (1 - T) * (R * S * L) = 1 := by
    rw [← mul_assoc, ← mul_assoc, he, mul_assoc R (1 - B) S, hi', mul_one, hr]
  have hinv : e.symm.toContinuousLinearMap = R * S * L := by
    apply ContinuousLinearMap.ext
    intro x
    apply e.injective
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    rw [← heq] at hid
    exact (DFunLike.congr_fun hid x).symm
  rw [hinv]
  refine ((hs.mul_left R).mul_right L).congr_fun fun n => ?_
  change T ^ n = R * B ^ n * L
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_one, hr]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, ← mul_assoc R (B ^ n)]
    dsimp only [B]
    simp only [mul_assoc, show R * L = 1 from hr, mul_one]

theorem volterra_series (q : Icc a b) (A : Path a b (Y →L[ℝ] Y)) :
    HasSum (fun n : ℕ => volterraOperator q A ^ n)
      (volterraEquiv q A).symm.toContinuousLinearMap := by
  let β := 1 + 2 * ‖A‖
  have hp : 0 < β := by unfold β; positivity
  let L := pathWeight Y q (-β)
  let R := pathWeight Y q β
  let T := volterraOperator q A
  let B := L * T * R
  have hr : R * L = 1 := by simpa only [neg_neg] using pathWeight_inv (Y := Y) q (-β)
  have hc : ‖B‖ < 1 := by
    refine (volterra_conjugate_bound q A hp).trans_lt ((div_lt_iff₀ hp).mpr ?_)
    unfold β
    linarith [norm_nonneg A]
  exact conjugate_geometric L R T hr hc (volterraEquiv q A) rfl

def iterated (hab : a ≤ b) (A : ℝ → Y →L[ℝ] Y) (y : Y) (n : ℕ) :=
  extend hab ((volterraOperator (start hab) (coeff a b A) ^ n) (constantPath a b y))

theorem iterated_zero (hab : a ≤ b) (A : ℝ → Y →L[ℝ] Y) (y : Y) (t : ℝ) :
    iterated hab A y 0 t = y := by rw [iterated, pow_zero]; rfl

theorem iterated_succ (hab : a ≤ b) {A : ℝ → Y →L[ℝ] Y} (ha : ContinuousOn A (Icc a b))
    (y : Y) (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    iterated hab A y (n+1) t = ∫ s in a..t, A s (iterated hab A y n s) := by
  let T := volterraOperator (start hab) (coeff a b A)
  let u := (T ^ n) (constantPath a b y)
  change extend hab ((T ^ (n + 1)) (constantPath a b y)) (⟨t,ht⟩ : Icc a b) = _
  rw [extend_coe, pow_succ']
  change (∫ s in a..t, extend hab (pathOperator (coeff a b A) u) s) = _
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro s hs
  let r : Icc a b := ⟨s, hs.1, hs.2.trans ht.2⟩
  change extend hab (pathOperator (coeff a b A) u) r = A r (extend hab u r)
  rw [extend_coe, extend_coe, ← coeff_apply ha]
  rfl

theorem solve_hasSum (hab : a ≤ b) (A : ℝ → Y →L[ℝ] Y) (y : Y) {t : ℝ} (ht : t ∈ Icc a b) :
    HasSum (fun n => iterated hab A y n t) (solve hab A y t) := by
  let q := start hab
  let u := constantPath a b y
  let r : Icc a b := ⟨t,ht⟩
  have hs := (ContinuousLinearMap.apply ℝ (Path a b Y) u).hasSum
    (volterra_series q (coeff a b A))
  have he := (ContinuousMap.evalCLM ℝ (M := Y) r).hasSum hs
  change HasSum (fun n => iterated hab A y n r) (solve hab A y r)
  simp only [iterated, solve, extend_coe]
  exact he

end Curvature.ParameterODE
