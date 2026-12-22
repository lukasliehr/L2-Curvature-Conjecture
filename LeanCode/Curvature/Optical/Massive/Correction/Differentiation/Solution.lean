import Curvature.Optical.Massive.Correction.Differentiation.Input

/-!
# Differentiating the corrected inverse equation

For `st:a16-massive:correction`, steps 1 and 2, the increment
estimate is only needed on the frozen solution. Both the solution and
the corrected gradient therefore have square-integrable derivatives.
Subtracting the strongly continuous action on the solution difference
quotient identifies the remaining derivative as the frozen one.
-/

open Filter MeasureTheory Set TopologicalSpace Module
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Correction.Differentiation

open Sharp (X time slab time_open)
open Sobolev (L2Class Hs)
open Heat.Parameter (Time)
open Fourier.TimeSlices (length Represents WeakTime interval_integrable)
open EnergySpace (clock clock_eq)
open FaceTraces (Encoding H V G System L LCost)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {s K : ℝ}

theorem frozen {T : Time s → E →L[ℂ] Y} (hT : Strong T K) {τ : ℝ → Time s} {t : ℝ}
    (ht : ContinuousAt τ t) {u : ℝ → E} {v : ℝ → Y} {a : E} {b : Y}
    (he : ∀ r, v r = T (τ r) (u r)) (hu : HasDerivAt u a t) (hv : HasDerivAt v b t) :
    HasDerivAt (fun r => T (τ r) (u t)) (b - T (τ t) a) t := by
  have hh : HasDerivAt (fun r => T (τ r) (u r-u t)) (T (τ t) a) t := by
    rw [hasDerivAt_iff_tendsto_slope] at hu ⊢
    have hg := (hT.joint.tendsto (τ t,a)).comp ((ht.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hu)
    apply hg.congr'
    exact .of_forall fun r => by
      simp only [Function.comp_apply,slope_def_module,sub_self,map_zero,sub_zero,
        ContinuousLinearMap.map_smul_of_tower]
  refine (hv.sub hh).congr_of_eventuallyEq (.of_forall fun r => ?_)
  rw [Pi.sub_apply,he,map_sub,sub_sub_cancel]

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {C₀ h η m C b B : ℝ} {D : Block W}
    {F : Family C₀ h η s} {M : ∀ t, Graph.Models D (F.slice t) C}
    {Λ : G W →L[ℂ] G W} {z : FaceTraces.CovectorData s b}
    (S : System F M Λ z) (d : FaceTraces.Data s W m)

theorem clock_on (F : Family C₀ h η s) : ContinuousOn (clock F) (Icc 0 s) := by
  rw [continuousOn_iff_continuous_restrict]
  exact continuous_id.congr (fun t => (clock_eq F t).symm)

theorem difference (hd : D.Clifford) (a b : Time s) :
    S.solution d b - S.solution d a = S.inverse b (d.p b-d.p a -
      D.A.compLpL 2 volume (L (M b) Λ (z.z b) (S.solution d a) -
      L (M a) Λ (z.z a) (S.solution d a))) := by
  have ha : (S.inverse a).symm (S.solution d a) = d.p a :=
    (S.inverse a).symm_apply_apply _
  have hb : (S.inverse b).symm (S.solution d b) = d.p b :=
    (S.inverse b).symm_apply_apply _
  rw [S.inverse_shift hd] at ha
  apply (S.inverse b).symm.injective
  rw [map_sub,hb,ContinuousLinearEquiv.symm_apply_apply,S.inverse_shift hd,← ha,map_sub]
  abel

def IncrementBound (B : ℝ) : Prop :=
  ∀ a b : Time s, a ≤ b →
    ‖L (M b) Λ (z.z b) (S.solution d a) - L (M a) Λ (z.z a) (S.solution d a)‖ ≤
      B * (b.val - a.val)

theorem solution_bound (hd : D.Clifford) (hinc : IncrementBound S d B)
    {p : ℝ → H W} (hi : ∀ a ∈ Icc 0 s, ∀ b ∈ Icc 0 s,
      d.p (clock F b)-d.p (clock F a) = ∫ t in a..b, p t)
    (a : ℝ) (ha : a ∈ Icc 0 s) (b : ℝ) (hb : b ∈ Icc 0 s) (hab : a ≤ b) :
    ‖S.solution d (clock F b) - S.solution d (clock F a)‖ ≤
      4 * ((∫ t in a..b, ‖p t‖) + (2*B)*(b-a)) := by
  have h₀ : clock F a ≤ clock F b := by rw [clock,clock,dif_pos ha,dif_pos hb]; exact hab
  have h₁ := hinc _ _ h₀
  have hv (r : ℝ) (hr : r ∈ Icc 0 s) : (clock F r).val = r := by rw [clock,dif_pos hr]
  rw [hv a ha,hv b hb] at h₁
  rw [difference S d hd,hi a ha b hb]
  refine (S.inverse_strong.bound _ _).trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (intervalIntegral.norm_integral_le_integral_norm hab) ?_))
    (by norm_num))
  rw [mul_assoc]
  exact ((D.A.compLpL 2 volume).le_of_opNorm_le
    (D.A.norm_compLpL_le.trans (Graph.contraction_norm hd)) _).trans
      (mul_le_mul_of_nonneg_left h₁ (by norm_num))

end Curvature.Optical.Massive.Correction.Differentiation
