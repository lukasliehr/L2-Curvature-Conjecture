import Curvature.Optical.Massive.FaceTraces
import Curvature.Fourier.TimeSlices.Constant

/-!
# The second differentiated equation

The exact corrected shift identity is an equality of continuous
paths in the fixed pivot. Test it against scalar time derivatives,
move both fixed maps through the Bochner integral, and use test
separation. No choice of differentiable representatives is used.
-/

open Filter MeasureTheory Set TopologicalSpace Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real Distributions
noncomputable section

namespace Curvature.Optical.Massive.Correction.Energy

open Sharp (X time slab)
open Sobolev (L2Class Hs Gradient)
open Heat.Parameter (Time)
open Fourier.TimeSlices (WeakTime length test_mul deriv_test_mul window)
open EnergySpace (clock clock_eq)
open FaceTraces (H V G Y)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

variable {s : ℝ}

section Abstract

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {u u' : ℝ → E} {v v' : ℝ → F} {p p' : ℝ → W}

theorem differentiate (A : E →L[ℝ] W) (B : F →L[ℝ] W)
    (hu : ContinuousOn u (Icc 0 s)) (hv : ContinuousOn v (Icc 0 s))
    (h₁ : MemLp u' 2 (time s)) (h₂ : MemLp v' 2 (time s)) (h₃ : MemLp p' 2 (time s))
    (wu : WeakTime 0 s u u') (wv : WeakTime 0 s v v') (wp : WeakTime 0 s p p')
    (he : ∀ t, A (u t) + B (v t) = p t) :
    ∀ᵐ t ∂time s, A (u' t) + B (v' t) = p' t := by
  rw [Sharp.time_open] at h₁ h₂ h₃ ⊢
  have ha := A.integrable_comp (h₁.integrable (by norm_num))
  have hb := B.integrable_comp (h₂.integrable (by norm_num))
  have hc := h₃.integrable (by norm_num)
  have hi : Integrable u (length 0 s) :=
    (hu.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hj : Integrable v (length 0 s) :=
    (hv.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hz : (fun t => (A (u' t) + B (v' t)) - p' t) =ᵐ[length 0 s] 0 := by
    refine Sobolev.test_separation (Ω := window 0 s)
      (IntegrableOn.locallyIntegrableOn ((ha.add hb).sub hc)) ?_
    intro φ
    change (∫ t, φ t • (A (u' t) + B (v' t) - p' t) ∂length 0 s) = 0
    have hu' := A.integrable_comp (test_mul (h₁.integrable (by norm_num)) φ)
    have hv' := B.integrable_comp (test_mul (h₂.integrable (by norm_num)) φ)
    have h₀ := wp φ
    simp_rw [← he,smul_add,← map_smul] at h₀
    rw [integral_add (A.integrable_comp (deriv_test_mul hi φ))
      (B.integrable_comp (deriv_test_mul hj φ)),A.integral_comp_comm (deriv_test_mul hi φ),
      B.integral_comp_comm (deriv_test_mul hj φ),wu φ,wv φ,map_neg,map_neg,
      ← neg_add,neg_inj] at h₀
    simp_rw [smul_sub,smul_add,← map_smul]
    erw [integral_sub (hu'.add hv') (test_mul hc φ),integral_add hu' hv',
      A.integral_comp_comm (test_mul (h₁.integrable (by norm_num)) φ),
      B.integral_comp_comm (test_mul (h₂.integrable (by norm_num)) φ),h₀,sub_self]
  exact hz.mono fun _ hx => sub_eq_zero.mp hx

end Abstract

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {C₀ h η C b m : ℝ} {D : Block W}
    {F : Family C₀ h η s} {M : ∀ t, Graph.Models D (F.slice t) C}
    {Λ : G W →L[ℂ] G W} {z : FaceTraces.CovectorData s b}
    (S : FaceTraces.System F M Λ z) (d : FaceTraces.Data s W m)

theorem continuous_clock {Y : Type*} [TopologicalSpace Y] {U : Time s → Y}
    (hU : Continuous U) : ContinuousOn (U ∘ clock F) (Icc 0 s) := by
  rw [continuousOn_iff_continuous_restrict]
  change Continuous (fun t : Time s => U (clock F t))
  simp only [clock_eq]
  exact hU

theorem equation (hd : D.Clifford) (hU : Continuous (S.correctedGradient d))
    {g : ℝ → H (G W)} {ξ : ℝ → V W} {p' : ℝ → H W}
    (hg : MemLp g 2 (time s)) (hξ : MemLp ξ 2 (time s)) (hp : MemLp p' 2 (time s))
    (wg : WeakTime 0 s (S.correctedGradient d ∘ clock F) g)
    (wξ : WeakTime 0 s (S.solution d ∘ clock F) ξ)
    (wp : WeakTime 0 s (d.p ∘ clock F) p') :
    ∀ᵐ t ∂time s, D.A.compLpL 2 volume (g t) +
      Complex.I • Hs.physical zero_le_one (ξ t) = p' t := by
  let A : H (G W) →L[ℝ] H W := (D.A.compLpL 2 (volume : Measure X)).restrictScalars ℝ
  let B : V W →L[ℝ] H W := (Complex.I • Hs.physical zero_le_one).restrictScalars ℝ
  refine differentiate A B (continuous_clock hU) (continuous_clock (S.solution_continuous d))
    hg hξ hp wg wξ wp fun t => ?_
  let a := clock F t
  exact (S.inverse_shift hd a (S.solution d a)).symm.trans
    ((S.inverse a).symm_apply_apply (d.p a))

end Curvature.Optical.Massive.Correction.Energy
