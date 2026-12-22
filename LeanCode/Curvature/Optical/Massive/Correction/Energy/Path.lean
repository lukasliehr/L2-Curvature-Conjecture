import Curvature.Optical.Massive.Correction.Energy.Components
import Curvature.Optical.Massive.Correction.Spatial

/-!
# Energy of the corrected gradient from its differentiated equation

Apply the order-one space bound and the order-one-half initial
bound from the same corrected path estimates. The time derivative
is retained in the output, in the unweighted product measure.
-/

open Filter MeasureTheory Set TopologicalSpace Module FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.Correction.Energy

open Sharp (X Cutoff time slab)
open Sobolev (L2Class Hs Gradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Fourier.ProductL2 (slice)
open Fourier.TimeSlices (WeakTime)
open EnergySpace (clock clock_eq)
open FaceTraces (H V G Y)
open Slice (half)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {C₀ h η C b m s A : ℝ} {D : Block W}
    {F : Family C₀ h η s} {M : ∀ t, Graph.Models D (F.slice t) C}
    {Λ : G W →L[ℂ] G W} {z k : FaceTraces.CovectorData s b}
    (S : FaceTraces.System F M Λ z) (d : FaceTraces.Data s W m)
    (χ : Cutoff) {g : ℝ → H (G W)}

include χ in
theorem component (hE : FaceTraces.Estimates S k d A)
    (hg : MemLp g 2 (time s)) (hw : WeakTime 0 s (S.correctedGradient d ∘ clock F) g) :
    ∃ (f : ℝ × X → G W) (e : EnergySpace.Components s f),
      (∀ t : Time s, e.trace t = S.correctedGradient d t) ∧
      (∀ᵐ t ∂time s, (fun x => e.derivative (t,x)) =ᵐ[volume] g t) ∧
      e.size ≤ 21 * ENNReal.ofReal A + eLpNorm g 2 (time s) := by
  obtain ⟨_,u,_,_,_,hu,_,_,he,hn⟩ := hE.bulk
  have ha : eLpNorm u 2 (intervalMeasure s) ≤ ENNReal.ofReal A :=
    le_add_self.trans (le_self_add.trans (le_self_add.trans hn))
  obtain ⟨f,v,hf,hv,heq,hr⟩ := spatial F.time.1.le hu
  have hrep : ∀ᵐ t : Time s ∂intervalMeasure s,
      (fun x => f (t,x)) =ᵐ[volume] S.correctedGradient d t := by
    filter_upwards [hr,he] with t ht ht'
    rw [ht'.2.1] at ht
    exact ht
  obtain ⟨_,w,w',_,_,_,_,hw',hb⟩ := hE.sup (clock F 0)
  have hc : ‖w'‖ₑ ≤ ENNReal.ofReal A := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_left (norm_nonneg w)).trans
      ((le_add_of_nonneg_left (add_nonneg (add_nonneg (norm_nonneg _) lpNorm_nonneg)
        lpNorm_nonneg)).trans hb))
  obtain ⟨e,et,ed,en⟩ := components F χ hf hv hE.corrected hrep hg hw hw'
  rw [heq] at en
  exact ⟨f,e,et,ed,en.trans ((add_le_add (add_le_add ha le_rfl) (mul_le_mul_right hc _)).trans_eq
    (by ring))⟩

end Curvature.Optical.Massive.Correction.Energy
