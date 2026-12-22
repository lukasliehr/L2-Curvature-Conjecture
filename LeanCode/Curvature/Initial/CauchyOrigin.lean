import Curvature.Initial.CauchyOrigin.Limits

/-!
# Cauchy formulas on finite frequency balls

Step 4 of `st:fd091-1:energy`. The two integral representatives
are absolutely convergent at every spatial point, smooth and
equal almost everywhere to the given energy extension. No
unweighted square-integrability of the input is assumed.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.CauchyOrigin
open scoped Sobolev.Homogeneous
open Angular (Sphere Space)
open CauchyRows (X X₂ scale rep annular annular₂)
open FIO.Spectral (Energy)
open Inversion (Inputs Seed Sign Amplitude)
open Parabolic.Graph (Field)
open Optical.NormalData (plus minus)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {g gbar : Field} {u : Seed} {R₀ : ℝ}

theorem origin (D : Inversion.Data g gbar u R₀) (U : X →L[ℂ] Energy) (ha : Agrees D U)
    {R : ℝ} (hR : 0 < R) {f : X} (hf : Bounded R f) : Represents D U f := by
  refine ⟨hf.order,position_integrable D hR hf,velocity_integrable D hf,
    smooth_position D hR hf,smooth_velocity D hR hf,?_,?_⟩
  · exact identify (energy_position U hf) (fun n => (ha (sequence hf n)).1)
      (fun x => (uniform_position D hR hf (isCompact_singleton (x := x))).tendsto_at
        (mem_singleton x))
  exact identify (energy_velocity U hf) (fun n => (ha (sequence hf n)).2)
    (fun x => (uniform_velocity D hf (isCompact_singleton (x := x))).tendsto_at (mem_singleton x))

end Curvature.Initial.CauchyOrigin
