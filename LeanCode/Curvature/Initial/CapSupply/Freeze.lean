import Curvature.Initial.CapSupply.Symbol

/-!
# Freezing just the remainder

The Borel background stays in the frequency input. At a fixed
spatial point all three terms are absolutely integrable, so their
sum gives the exact output without an exceptional spatial set.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapSupply
open Angular (Sphere Space)
open ScalarAssembly (AngleSupport BallSupport band cap width extended)
open Bounds (D Bounded)
open Inversion (Seed Amplitude)
open Differentiate (unit normalization)
open Optical.NormalData (plus)
open PacketInput (Parameters Input)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


variable {P : Parameters} {ε V : ℝ} (I : Input P ε)
    {b₀ : Sphere → ℂ} {r : Amplitude} (H : Symbol b₀ r V) (ν : Sphere) {f g : D}

theorem split (hg : ⇑g.val =ᵐ[volume] fun ξ => b₀ (unit ξ) * f.val ξ) :
    I.phase.T plus H.bounded f =
      (I.phase.M plus g + fun x => r (x,ν) * I.phase.M plus f x) +
        I.phase.T plus (H.error_bounded ν) f := by
  let v := Inversion.p I.u plus
  let one : Amplitude := fun _ => 1
  have hb : Bounded one := ScalarAssembly.Symbol.one.bounded
  have hv : Measurable v := (I.phase.signed plus).smooth.continuous.measurable
  funext x
  change Bounds.integral v (amplitude b₀ r) f.val x =
    (Bounds.integral v one g.val x + r (x,ν) * Bounds.integral v one f.val x) +
      Bounds.integral v (error ν r) f.val x
  have h₁ := Bounds.section_integrable hv hb g x
  have h₂ := (Bounds.section_integrable hv hb f x).const_mul (r (x,ν))
  have h₃ := Bounds.section_integrable hv (H.error_bounded ν) f x
  rw [Bounds.integral,Bounds.integral,Bounds.integral,Bounds.integral,
    mul_smul_comm normalization,← smul_add,← smul_add]
  apply congrArg (normalization • ·)
  rw [← integral_const_mul,← integral_add h₁ h₂]
  erw [← integral_add (h₁.add h₂) h₃]
  apply integral_congr_ae
  filter_upwards [hg,Measure.ae_ne (volume : Measure Space) 0] with ξ he hn
  simp only [Pi.add_apply,Bounds.kernel,if_neg hn,amplitude,error,smul_eq_mul,one,mul_one,he]
  ring

include H in
theorem frozen_term :
    eLpNorm (fun x => r (x,ν) * I.phase.M plus f x) 2 I.geometry.volumeG ≤
      ENNReal.ofReal V * eLpNorm (I.phase.M plus f) 2 I.geometry.volumeG := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (H.value _) (norm_nonneg _)

end Curvature.Initial.CapSupply
