import Curvature.Optical.CutTrace.Basic
import Curvature.Initial.ForcedStrip.Measurable.Tests
import Curvature.Initial.Horizontal.FourierDerivative.Operator

/-!
# Compact test bounds and the horizontal Sobolev scale

Apply opposite-order duality to the classical slice distribution.
The tests characterize the exact norm without a prior assumption of
membership. Classical coordinate derivatives of the continuous weak
representatives are interpreted on compact tests by integration by parts.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X time)
open Sharp.ProductEnvelope (RealH)
open Sobolev (Hs axis)
open Sobolev.VectorDistribution (Test schwartz schwartz_apply)
open Initial.ForcedStrip

variable {a b B D : ℝ} {f g : X → ℝ}

theorem integrable_test (hf : Continuous f) (φ : Test 2 ℂ) :
    Integrable (fun y => φ y * (f y : ℂ)) volume :=
  (Complex.continuous_ofReal.comp hf).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    φ.continuous φ.hasCompactSupport

def size (a : ℝ) (f : X → ℝ) := Norms.size a (fun y => (f y : ℂ))

namespace Weak

theorem of_size (hB : 0 ≤ B) (hf : Continuous f) (hs : size a f ≤ ENNReal.ofReal B) :
    Weak a f B :=
  ⟨hB,hf,(Measurable.sublevel ((Complex.continuous_ofReal.comp hf).locallyIntegrable)
    hB a).mp hs⟩

theorem size_le (h : Weak a f B) : size a f ≤ ENNReal.ofReal B :=
  (Measurable.sublevel (Complex.continuous_ofReal.comp h.continuous).locallyIntegrable
    h.nonneg a).mpr h.bound

theorem represents (h : Weak a f B) :
    ∃ u : Hs a 2 ℂ, Norms.Represents (fun y => (f y : ℂ)) u ∧ ‖u‖ ≤ B := by
  obtain ⟨u,hu⟩ := Norms.finite_iff.mp (h.size_le.trans_lt ENNReal.ofReal_lt_top).ne
  have H := h.size_le
  rw [size,hu.size_eq,← ofReal_norm,ENNReal.ofReal_le_ofReal_iff h.nonneg] at H
  exact ⟨u,hu,H⟩

theorem of_action (hf : Continuous f) {u : Hs a 2 ℂ} (hu : ‖u‖ ≤ B)
    (he : ∀ φ : Test 2 ℂ, Hs.action a u (schwartz φ) = test f φ) :
    Weak a f B := by
  refine ⟨(norm_nonneg _).trans hu,hf,fun φ => ?_⟩
  rw [← he]
  exact (Hs.action_norm_le u _).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))

theorem mono (h : Weak a f B) (hle : B ≤ D) : Weak a f D :=
  ⟨h.nonneg.trans hle,h.continuous,fun φ =>
    (h.bound φ).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩

theorem lower (h : Weak a f B) (hle : b ≤ a) : Weak b f B :=
  of_size h.nonneg h.continuous ((Norms.lower_le hle _).trans h.size_le)

theorem neg (h : Weak a f B) : Weak a (fun y => -f y) B := by
  refine ⟨h.nonneg,h.continuous.neg,fun φ => ?_⟩
  simpa only [test,Complex.ofReal_neg,mul_neg,integral_neg,norm_neg] using h.bound φ

theorem add (h : Weak a f B) (h' : Weak a g D) :
    Weak a (fun y => f y + g y) (B + D) := by
  refine ⟨add_nonneg h.nonneg h'.nonneg,h.continuous.add h'.continuous,fun φ => ?_⟩
  simp only [test,Complex.ofReal_add,mul_add]
  rw [integral_add (integrable_test h.continuous φ) (integrable_test h'.continuous φ),add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.bound φ) (h'.bound φ))

theorem sub (h : Weak a f B) (h' : Weak a g D) :
    Weak a (fun y => f y - g y) (B + D) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem scale (h : Weak a f B) (c : ℝ) : Weak a (fun y => c * f y) (|c| * B) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nonneg,continuous_const.mul h.continuous,fun φ => ?_⟩
  simp only [test,Complex.ofReal_mul,mul_left_comm (φ _) (c:ℂ)]
  rw [integral_const_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.bound φ) (abs_nonneg _)

theorem sum {ι : Type*} [Fintype ι] {u : ι → X → ℝ} {M : ι → ℝ}
    (h : ∀ i, Weak a (u i) (M i)) : Weak a (fun y => ∑ i, u i y) (∑ i, M i) := by
  refine ⟨Finset.sum_nonneg fun i _ => (h i).nonneg,
    continuous_finsetSum _ fun i _ => (h i).continuous,fun φ => ?_⟩
  simp only [test,Complex.ofReal_sum,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_test (h i).continuous φ),Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (h i).bound φ)

theorem sum₂ {u : Fin 2 → X → ℝ} (h : ∀ i, Weak a (u i) B) :
    Weak a (fun y => ∑ i, u i y) (2 * B) := by
  simpa only [Fin.sum_univ_two,two_mul] using sum (M := fun _ => B) h

theorem of_L2 (hf : Continuous f) (hB : 0 ≤ B) (h : eLpNorm f 2 volume ≤ ENNReal.ofReal B) :
    Weak (-(1/2)) f B := by
  apply Weak.lower (a := 0) _ (by norm_num)
  apply of_size hB hf
  rw [size,Norms.size_zero (f := fun y => (f y : ℂ)) (Complex.continuous_ofReal.comp hf).aestronglyMeasurable,
    eLpNorm_congr_norm_ae (g := f) (.of_forall fun _ => Complex.norm_real _)]
  exact h

theorem of_positive (hf : Continuous f) (h : Positive a f B) : Weak a f B := by
  obtain ⟨ha,u,hu,he⟩ := h
  have hn : ‖Sharp.ProductEnvelope.scalar u‖ = ‖u‖ :=
    by simpa only [toReal_enorm] using congrArg ENNReal.toReal (Sharp.ProductEnvelope.scalar_enorm u)
  refine of_action (u := Sharp.ProductEnvelope.scalar u) hf (hn.trans_le hu) ?_
  intro φ
  rw [Hs.action_physical ha,Sharp.ProductEnvelope.scalar_physical ha,test]
  refine integral_congr_ae ?_
  filter_upwards [Sharp.ProductEnvelope.complex_ae (Hs.realPhysical ha u),he] with y hy hy'
  rw [hy,hy',schwartz_apply]
  rfl

theorem derivative (h : Weak a f B) (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    Weak (a-1) (fun y => fderiv ℝ f y (axis i)) B := by
  obtain ⟨u,hu,hn⟩ := h.represents
  have hd : Continuous (fun y => fderiv ℝ f y (axis i)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hnorm := (Initial.Horizontal.FourierDerivative.derivative a i).le_of_opNorm_le
    (Initial.Horizontal.FourierDerivative.norm_le a i) u
  rw [one_mul] at hnorm
  refine of_action hd (hnorm.trans hn) ?_
  intro φ
  let ψ := Sobolev.testD [axis i] φ
  have hψ (y : X) : ψ y = fderiv ℝ φ y (axis i) := by
    rw [show ψ = _ from rfl,Sobolev.testD_cons,Sobolev.testD_nil]
  have hg (y : X) : fderiv ℝ (fun x => (f x : ℂ)) y (axis i) =
      (fderiv ℝ f y (axis i) : ℂ) :=
    DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp y
      ((hf.differentiable (by simp) y).hasFDerivAt)).fderiv _
  have he : Hs.action (a-1) (Initial.Horizontal.FourierDerivative.derivative a i u)
      (schwartz φ) = -test f ψ :=
    (Initial.Horizontal.FourierDerivative.distribution a i u φ).trans (congrArg Neg.neg (hu.action ψ))
  rw [he,test,test]
  simp_rw [hψ,← hg]
  symm
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · simpa only [hψ] using integrable_test hf.continuous ψ
  · simpa only [hg] using integrable_test hd φ
  · exact integrable_test hf.continuous φ
  · exact fun y _ => φ.contDiff.differentiable (by simp) y
  · exact fun y _ => Complex.ofRealCLM.differentiableAt.comp y (hf.differentiable (by simp) y)

theorem half_derivative (h : Weak (1/2) f B) (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    Weak (-(1/2)) (fun y => fderiv ℝ f y (axis i)) B := by
  simpa only [show (1:ℝ)/2-1 = -(1/2) by norm_num] using h.derivative hf i

end Weak
end Curvature.Optical.CutTrace
