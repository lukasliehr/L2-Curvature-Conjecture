import Curvature.Optical.Lapse.Framed

/-!
# Provisional lapse data on a closed normal product

Definition `st:fm109-2:lapse-data`. The bounds are imposed on a smooth normal product with an
adapted frame.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint ChartSpace)
open Sobolev (ScalarEnergy)
open scoped Sobolev.Homogeneous

set_option synthInstance.maxSize 1536

/-- The clock speed and spatial metric have local smooth germs at
every point. Vacuum is the signed Ricci trace at the point itself.
The graph path fixes its value as a Lebesgue class at every time. -/
structure Data (s Λ η : ℝ) extends Framed s where
  time : s ∈ Ioc 0 1
  one : 1 ≤ Λ
  range : η ∈ Icc 0 1
  lapse : ∀ z ∈ slab s, n z ∈ Icc (1/2:ℝ) 1
  limit : ∀ t ∈ Icc 0 s, Tendsto (fun x => n (t,x)) (cocompact ChartSpace) (𝓝 1)
  comparison : ∀ z ∈ slab s, ∀ v, Λ⁻¹ * ‖v‖^2 ≤ g z v v ∧ g z v v ≤ Λ * ‖v‖^2
  vacuum : toFramed.Vacuum
  maximal : toFramed.Maximal
  graph : ∃ w : ℝ → ScalarEnergy, ContDiffOn ℝ 1 w (Icc 0 s) ∧
    ∀ t ∈ Icc 0 s, ⇑(ScalarEnergy.value (w t)) =ᵐ[volume] fun x => 1 - n (t,x)
  bound : toFramed.size ≤ ENNReal.ofReal η

end Curvature.Optical.Lapse
