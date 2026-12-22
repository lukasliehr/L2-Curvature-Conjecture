import Curvature.Initial.SelectedCartesian.Arrays

/-!
# First order estimates on complementary spatial sets

Both restricted norms use the uncut representative and its actual
differential. A common inequality then supplies the full-space
unitary H¹ norm of each angular array.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedCartesian
open Annulus (CutoffInput Parameters)
open Extension.Classical (Choices Setup)
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Γ grad form field)
open Sobolev (classicalGradient Gradient axis)
open PacketInput (H2real)
open DiagonalCaps (H1real)
open ForcedStrip (Low)
open Continuity (frame length dV)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

structure FirstBounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ambient) (f : Ambient → E) (C ε : ℝ) : Prop where
  value : eLpNorm f 2 μ ≤ ENNReal.ofReal (C * ε)
  gradient : eLpNorm (classicalGradient f) 2 μ ≤ ENNReal.ofReal (C * ε)

def inner := volume.restrict core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Ambient → E}
    {C A ε : ℝ}

theorem FirstBounds.core_eq (h : FirstBounds inner f C ε) (hh : EqOn f g core) :
    FirstBounds inner g C ε := by
  have he : g =ᵐ[inner] f :=
    (ae_restrict_mem (μ := volume) core_open.measurableSet).mono fun _ hx => hh.symm hx
  have hd : classicalGradient g =ᵐ[inner] classicalGradient f :=
    (ae_restrict_mem (μ := volume) core_open.measurableSet).mono fun _ hx =>
      gradient_eq core_open hh.symm hx
  exact ⟨(eLpNorm_congr_ae he).trans_le h.value,(eLpNorm_congr_ae hd).trans_le h.gradient⟩

theorem FirstBounds.enlarge {μ : Measure Ambient} (h : FirstBounds μ f C ε)
    (he : 0 ≤ ε) (hc : C ≤ A) : FirstBounds μ f A ε :=
  ⟨h.value.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc he)),
    h.gradient.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc he))⟩

theorem FirstBounds.combine {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : Ambient → V}
    (h : FirstBounds inner F C ε) (ho : FirstBounds outer F A ε)
    (hf : ContDiff ℝ 1 F) (hc : 0 ≤ C) (ha : 0 ≤ A) (he : 0 ≤ ε) :
    H1real F ≤ ENNReal.ofReal (2 * (C + A) * ε) := by
  refine (h1_split core_open.measurableSet hf h.value h.gradient ho.value ho.gradient).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Curvature.Initial.SelectedCartesian
