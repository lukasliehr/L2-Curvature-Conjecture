import Curvature.LowReference.Bilinear.Result
import Curvature.LowReference.Improvement.Sizes
import Curvature.LowReference.Prefix.Connection
import Curvature.LowReference.Prefix.Curvature
import Curvature.LowReference.Prefix.Screens

/-!
# The curvature and the connection at the endpoint

The first half of step 2 of Lemma `st:fd180-2:uniform`. From `P_B + e_rem ≤ C_Pε` and the screen
estimates the regional lemma gives `Φ₁₃'(S) ≤ W ≤ Cεm²` and `D(S) ≤ Cε`. The curvature lemma gives
`Φ₁(S) + Φ₂(S) ≤ Cε`, because `m^{3/2} ≤ ε` and `√ε m ≤ ε`. With the ordered Hessian bound this is
the joint hypothesis of the connection lemma at a constant which is fixed before M. That lemma gives
`Φ₃(S) ≤ Cε`, `Φ₄(S) ≤ CMm²` and `|A₀| ≤ Cm²`.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.NormalRecord

open Initial.Annulus (Parameters)
open Optical.Lapse (slab)
open Optical.Lapse.Framed (len)
open Strategy (Pair)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The endpoint bounds of the curvature, of the distortion and of the connection with one constant,
where `m = Mε`. -/
structure Prefix.CurvatureBounds {Q : PrefixChoices p} {M d ε : ℝ} (N : Prefix.{u} Q M d ε)
    (C : ℝ) : Prop where
  /-- `Φ₁₃'(S) ≤ Cεm²` -/
  work : N.record.datum.R.Φ N.record.length.1 le_rfl (some .b13') ≤
    ENNReal.ofReal (C*(ε*(M*ε)^2))
  /-- `D(S) ≤ Cε` -/
  distortion : N.record.distortion N.record.S ≤ ENNReal.ofReal (C*ε)
  /-- `Φ₁(S) + Φ₂(S) ≤ Cε` -/
  curvature : N.record.datum.R.Φ N.record.length.1 le_rfl (some .b1) +
    N.record.datum.R.Φ N.record.length.1 le_rfl (some .b2) ≤ ENNReal.ofReal (C*ε)
  /-- `Φ₃(S) ≤ Cε` -/
  spatial : N.record.datum.R.Φ N.record.length.1 le_rfl (some .b3) ≤ ENNReal.ofReal (C*ε)
  /-- `Φ₄(S) ≤ CMm²` -/
  temporal : N.record.datum.R.Φ N.record.length.1 le_rfl (some .b4) ≤
    ENNReal.ofReal (C*(M*(M*ε)^2))
  /-- `|A₀| ≤ Cm²` on the closed slab -/
  electric : ∀ z ∈ slab N.record.S, len N.record.datum.framed.pairs₀ z ≤ C*(M*ε)^2

/-- The square root of the curvature work: `√W ≤ Cε` for `W ≤ Cεm²` with `C ≥ 1`. -/
private theorem root_work {δ M ε C : ℝ} (H : SmallSizes δ M ε) (hC : 1 ≤ C) {W : ℝ≥0∞}
    (h : W ≤ ENNReal.ofReal (C*(ε*(M*ε)^2))) : √W.toReal ≤ C*ε := by
  have hM : 0 ≤ M := zero_le_one.trans H.one_le
  have hε : 0 ≤ ε := H.pos.le
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have h₁ : W.toReal ≤ C*(ε*(M*ε)^2) := ENNReal.toReal_le_of_le_ofReal (by positivity) h
  refine Real.sqrt_le_iff.mpr ⟨by positivity,h₁.trans ?_⟩
  have h₂ : (√ε*(M*ε))^2 ≤ ε^2 := pow_le_pow_left₀ (by positivity) H.mixed 2
  have h₃ : (√ε*(M*ε))^2 = ε*(M*ε)^2 := by rw [mul_pow,Real.sq_sqrt hε]
  rw [h₃] at h₂
  calc C*(ε*(M*ε)^2) ≤ C*ε^2 := mul_le_mul_of_nonneg_left h₂ hC₀
    _ ≤ C^2*ε^2 := mul_le_mul_of_nonneg_right (le_self_pow₀ hC two_ne_zero) (sq_nonneg _)
    _ = (C*ε)^2 := (mul_pow _ _ _).symm

/-- The first half of step 2 of Lemma `st:fd180-2:uniform`. The thresholds are those of the
connection lemma. The constant depends on the low choices, on `C_P` and on the constant of the
screen lemma, and it is chosen before M. -/
theorem curvature_step (Q : PrefixChoices p) : ∃ d₄ δ₄ : ℝ, 0 < d₄ ∧ 0 < δ₄ ∧
    ∀ {CP Cs : ℝ}, 1 ≤ CP → 1 ≤ Cs → ∃ C : ℝ, 1 ≤ C ∧
      ∀ {δ M d ε : ℝ} (N : Prefix.{u} Q M d ε)
        (X : ∀ a : Fin 3 × Pair, N.record.datum.geometry.RadialData (N.record.potentials a)),
        SmallSizes δ M ε → d ≤ d₄ → M*ε ≤ δ₄ →
        ENNReal.ofReal (∑ a, (X a).budget) + N.record.remainderNorm ≤ ENNReal.ofReal (CP*ε) →
        N.ScreenBounds Cs → N.CurvatureBounds C := by
  obtain ⟨d₄,δ₄,hd₄,hδ₄,conn⟩ := connection_improvement.{u} Q
  obtain ⟨C₈,hC₈,curv⟩ := curvature_improvement.{u} Q
  refine ⟨d₄,δ₄,hd₄,hδ₄,fun {CP Cs} hP hs => ?_⟩
  have hR := one_le_regionalConstant
  have hW : 1 ≤ regionalConstant*CP := one_le_mul_of_one_le_of_one_le hR hP
  set CW : ℝ := regionalConstant*CP with hCW
  have hF : 1 ≤ C₈*(2+CW) := one_le_mul_of_one_le_of_one_le hC₈ (by linarith)
  set CF : ℝ := C₈*(2+CW) with hCF
  obtain ⟨C₄,hC₄,conn⟩ := conn (CF+Cs) (by linarith)
  refine ⟨CW+CF+2*C₄,by linarith,fun {δ M d ε} N X H hd hm hB hS => ?_⟩
  have hM : 0 ≤ M := zero_le_one.trans H.one_le
  have hε : 0 ≤ ε := H.pos.le
  have hq : 0 ≤ M*(M*ε)^2 := mul_nonneg hM (sq_nonneg _)
  have hR₀ : 0 ≤ regionalConstant := zero_le_one.trans hR
  have hP₀ : 0 ≤ CP := zero_le_one.trans hP
  obtain ⟨r₁,r₂,r₃⟩ := regional_curvature N X
  have w₁ : N.trilinearIntegral ≤ ENNReal.ofReal (CW*(ε*(M*ε)^2)) := by
    refine r₂.trans ((mul_le_mul_left (mul_le_mul_right hB _) _).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul hR₀,← ENNReal.ofReal_mul (by positivity),hCW]
    exact congrArg _ (by ring)
  have w₂ : N.trilinearIntegral < ⊤ := w₁.trans_lt ENNReal.ofReal_lt_top
  have c₁ : N.record.datum.R.Φ N.record.length.1 le_rfl (some .b1) +
      N.record.datum.R.Φ N.record.length.1 le_rfl (some .b2) ≤ ENNReal.ofReal (CF*ε) := by
    refine (curv N w₂).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hCF,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC₈)
    have := root_work H hW w₁
    linarith [H.half]
  have c₂ : N.record.datum.R.Φ N.record.length.1 le_rfl (some .b1) +
      N.record.datum.framed.mixed ⊤ 2
        (N.record.datum.framed.d (N.record.datum.framed.d N.record.potentials)) ≤
      ENNReal.ofReal ((CF+Cs)*(ε+M*(M*ε)^2)) := by
    refine (add_le_add (le_self_add.trans c₁) (le_self_add.trans hS.hessian)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ CF*(M*(M*ε)^2) := mul_nonneg (zero_le_one.trans hF) hq
    linarith
  obtain ⟨k₁,k₂,k₃⟩ := conn N hd hm c₂
  have up {a b : ℝ} (hb : 0 ≤ b) (h : a ≤ CW+CF+2*C₄) :
      ENNReal.ofReal (a*b) ≤ ENNReal.ofReal ((CW+CF+2*C₄)*b) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h hb)
  refine ⟨r₁.trans (w₁.trans (up (by positivity) (by linarith))),?_,
    c₁.trans (up hε (by linarith)),k₁.trans ?_,k₂.trans (up hq (by linarith)),
    fun z hz => (k₃ z hz).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩
  · refine (r₃ N.record.S ⟨N.record.length.1.le,le_rfl⟩).trans
      ((mul_le_mul_right hB _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hS : √N.record.S ≤ 1 := Real.sqrt_le_one.mpr N.record.length.2
    calc regionalConstant*√N.record.S*(CP*ε) = CW*ε*√N.record.S := by rw [hCW]; ring
      _ ≤ CW*ε := mul_le_of_le_one_right (by positivity) hS
      _ ≤ (CW+CF+2*C₄)*ε := mul_le_mul_of_nonneg_right (by linarith) hε
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (up hε (by linarith : 2*C₄ ≤ CW+CF+2*C₄))
    have := mul_le_mul_of_nonneg_left H.quadratic (zero_le_one.trans hC₄)
    linarith

end Curvature.NormalRecord
