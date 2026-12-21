import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# A smooth radial coordinate on the line

For Lemma 134.10 (`st:fm205-2:radial-end`), use the same formula
on the entire real line. The smooth increasing perturbation of the
identity has derivative at least one, so the inverse is smooth too.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Restart.RadialEnd

def offset (b s : ℝ) := (b-1) * (Real.smoothTransition (2*(s-b)-1)-1)
def radius (b s : ℝ) := s + offset b s

theorem formula (b s : ℝ) :
    radius b s = s - (b-1) * (1-Real.smoothTransition (2*(s-b)-1)) := by
  unfold radius offset
  ring

variable {b s : ℝ}

theorem offset_smooth (b : ℝ) : ContDiff ℝ ∞ (offset b) :=
  contDiff_const.mul
    ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const)).sub contDiff_const)

theorem radius_smooth (b : ℝ) : ContDiff ℝ ∞ (radius b) :=
  contDiff_id.add (offset_smooth b)

theorem affine (h : s ≤ b + 1/2) : radius b s = s-b+1 := by
  rw [formula,Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem unchanged (h : b+1 ≤ s) : radius b s = s := by
  rw [formula,Real.smoothTransition.one_of_one_le (by linarith),sub_self,mul_zero,sub_zero]

theorem initial (b : ℝ) : radius b b = 1 := by rw [affine (by linarith)]; ring

theorem lower (b : ℝ) : radius b (b-1/2) = 1/2 := by rw [affine (by linarith)]; ring

variable (hb : 1 < b)
include hb

theorem monotone : Monotone (offset b) := by
  intro s t h
  exact mul_le_mul_of_nonneg_left (sub_le_sub (Real.smoothTransition.monotone
    (by linarith : 2*(s-b)-1 ≤ 2*(t-b)-1)) le_rfl) (sub_pos.mpr hb).le

theorem difference {s t : ℝ} (h : s ≤ t) : t-s ≤ radius b t - radius b s := by
  unfold radius
  linarith [monotone hb h]

theorem increasing : StrictMono (radius b) :=
  fun _ _ h => add_lt_add_of_lt_of_le h (monotone hb h.le)

theorem radius_deriv (s : ℝ) : 1 ≤ deriv (radius b) s := by
  have he := ((hasDerivAt_id s).add ((offset_smooth b).differentiable (by simp) s).hasDerivAt).deriv
  change deriv (radius b) s = 1 + deriv (offset b) s at he
  rw [he]
  exact le_add_of_nonneg_right ((monotone hb).deriv_nonneg)

theorem onto : Function.Surjective (radius b) := by
  intro y
  have he : y ≤ y+b-1 := by linarith
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc he (radius_smooth b).continuous.continuousOn
    (show y ∈ Icc (radius b y) (radius b (y+b-1)) from by
      rw [formula,formula]
      have h₁ := Real.smoothTransition.le_one (2*(y-b)-1)
      have h₂ := Real.smoothTransition.nonneg (2*(y+b-1-b)-1)
      constructor <;> nlinarith)
  exact ⟨x,hx⟩

def line (hb : 1 < b) : ℝ ≃ₜ ℝ :=
  let e := (increasing hb).orderIsoOfSurjective _ (onto hb)
  { toEquiv := e.toEquiv
    continuous_toFun := e.continuous
    continuous_invFun := e.symm.continuous }

@[simp] theorem line_apply (s : ℝ) : line hb s = radius b s := rfl

theorem inverse_smooth : ContDiff ℝ ∞ (line hb).symm :=
  (line hb).contDiff_symm_deriv (f' := deriv (radius b))
    (fun s => (zero_lt_one.trans_le (radius_deriv hb s)).ne')
    (fun s => ((radius_smooth b).differentiable (by simp) s).hasDerivAt)
    (radius_smooth b)

theorem inverse_lt_iff (r t : ℝ) : r < (line hb).symm t ↔ radius b r < t := by
  rw [← (increasing hb).lt_iff_lt (a := r) (b := (line hb).symm t)]
  exact iff_of_eq (congrArg (radius b r < ·) ((line hb).apply_symm_apply t))

end Curvature.Restart.RadialEnd
