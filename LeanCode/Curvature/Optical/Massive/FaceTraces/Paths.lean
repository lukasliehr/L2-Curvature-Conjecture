import Curvature.Optical.Massive.FaceTraces.Correction

/-!
# Continuous corrected paths

The ordinary shift, contraction and gradient act on the fixed
component spaces. Only the pivot correction is required to be
strongly continuous. The higher-order action is identified by
injectivity of the inclusion.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces

open Sharp (X Cutoff)
open Sobolev (L2Class Hs Gradient HasWeakGradient)
open Slice (half ChartEstimate)
open Graph (read Models)
open Heat.Parameter (Time)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 650000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {C₀ h η C K s b m : ℝ} {D : Block W}
    (F : Family C₀ h η s) (M : ∀ t, Models D (F.slice t) C)
    (Λ : G W →L[ℂ] G W) (z : CovectorData s b)

structure System where
  N : ∀ t, Correction (perturb (M t) Λ (z.z t))
  regular : ∀ t, ∀ f : Y W, ∃ p : Y W,
    Hs.physical half.1.le p = (N t).e.symm (Hs.physical half.1.le f) ∧ ‖p‖ ≤ 2 * ‖f‖

theorem system (χ : Cutoff) (hd : D.Clifford) (hΛ : ‖Λ‖ ≤ 2)
    (hc : ∀ t, ChartEstimate (M t) K) (hz : loss W K * b ≤ 1/2) :
    Nonempty (System F M Λ z) := by
  choose N hn using fun t => correct (M t) Λ χ hd hΛ (hc t) (z.z t)
    ((mul_le_mul_of_nonneg_left (z.half t) loss_pos.le).trans hz)
  exact ⟨N,hn⟩

def LCost (C b : ℝ) := 2*C+2*(quarticCost*b)

theorem L_strong (hC : 0 ≤ C) (hΛ : ‖Λ‖ ≤ 2) (hb : 0 ≤ b) :
    Strong (fun t => L (M t) Λ (z.z t)) (LCost C b) := by
  have hc := grad_strong F M hC
  have hq := quarticCost_pos
  refine ⟨by unfold LCost; positivity,fun t => ?_,fun u => ?_⟩
  · refine (norm_sub_le _ _).trans (add_le_add (hc.opNorm t)
      (((Λ.compLpL 2 volume).opNorm_comp_le _).trans ?_))
    exact mul_le_mul (Λ.norm_compLpL_le.trans hΛ)
      ((tensor_norm (W := W) _).trans (mul_le_mul_of_nonneg_left (z.half t) hq.le))
      (norm_nonneg _) (by norm_num)
  exact (hc.continuous u).sub ((Λ.compLpL 2 volume).continuous.comp
    ((tensor_continuous.comp z.continuous).clm_apply (continuous_const (y := u))))

private theorem path {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {T : Time s → E →L[ℂ] Y} {a : ℝ}
    (ht : Strong T a) {f : Time s → E} (hf : Continuous f) :
    Continuous fun t => T t (f t) :=
  ht.joint.comp (continuous_id.prodMk hf)

namespace System

variable {F M Λ z} (S : System F M Λ z)

def inverse (t : Time s) := corrected (M t) Λ (S.N t)

theorem inverse_shift (hd : D.Clifford) (t : Time s) (v : V W) :
    (S.inverse t).symm v = D.A.compLpL 2 volume (L (M t) Λ (z.z t) v) +
      Complex.I • Hs.physical zero_le_one v :=
  corrected_shift _ _ hd _ _

theorem correction_strong :
    Strong (fun t => (S.N t).e.symm.toContinuousLinearMap) 2 := by
  refine Correction.strong S.N fun u => ?_
  have hb : Continuous (fun t => B (M t) u) := (B_strong F M).continuous u
  simp only [perturb_apply]
  exact ((D.A.comp Λ).compLpL 2 volume).continuous.comp
    ((tensor_continuous.comp z.continuous).clm_apply hb)

theorem inverse_strong : Strong (fun t => (S.inverse t).toContinuousLinearMap) 4 := by
  have he := (B_strong F M).comp S.correction_strong
  rw [show (2:ℝ)*2 = 4 by norm_num] at he
  exact he

variable (d : Data s W m)

def input (t : Time s) := (S.N t).e.symm (d.p t)
def solution (t : Time s) := S.inverse t (d.p t)
def gradient (t : Time s) := grad (M t) (S.solution d t)
def correctedGradient (t : Time s) := L (M t) Λ (z.z t) (S.solution d t)

theorem input_eq (t : Time s) :
    S.input d t = d.p t + (D.A.comp Λ).compLpL 2 volume (tensor (z.z t) (S.solution d t)) :=
  (S.N t).solve (d.p t)

theorem solution_eq (t : Time s) : S.solution d t = B (M t) (S.input d t) := rfl
theorem gradient_eq (t : Time s) : S.gradient d t = (M t).R₀ (S.input d t) := rfl
theorem correctedGradient_eq (t : Time s) :
    S.correctedGradient d t = S.gradient d t -
      Λ.compLpL 2 volume (tensor (z.z t) (S.solution d t)) := rfl

theorem input_continuous : Continuous (S.input d) :=
  S.correction_strong.joint.comp (continuous_id.prodMk d.continuous)

theorem solution_continuous : Continuous (S.solution d) :=
  S.inverse_strong.joint.comp (continuous_id.prodMk d.continuous)

theorem gradient_continuous (hC : 0 ≤ C) : Continuous (S.gradient d) :=
  path (grad_strong F M hC) (S.solution_continuous d)

theorem correctedGradient_continuous (hC : 0 ≤ C) (hΛ : ‖Λ‖ ≤ 2) (hb : 0 ≤ b) :
    Continuous (S.correctedGradient d) :=
  path (L_strong F M Λ z hC hΛ hb) (S.solution_continuous d)

theorem input_half (t : Time s) :
    ∃ p : Y W, Hs.physical half.1.le p = S.input d t ∧ ‖p‖ ≤ 2*m := by
  obtain ⟨f,hf,hb⟩ := d.half t
  obtain ⟨p,hp,hn⟩ := S.regular t f
  rw [hf] at hp
  exact ⟨p,hp,hn.trans (mul_le_mul_of_nonneg_left hb (by norm_num))⟩

end System
end Curvature.Optical.Massive.FaceTraces
