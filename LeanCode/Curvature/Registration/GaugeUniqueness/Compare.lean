import Curvature.Registration.GaugeUniqueness.Pull

/-!
# Comparing first jets in the images of two harmonic charts

Both inverse maps and their differentials agree on the image cap.
Use the pullback derivative with the two moving vector arguments to
obtain the first derivatives of all matrix entries there.

See `st:registration:gauge-uniqueness`.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration.Gauge

open Einstein
open Sobolev (axis Domain)


variable {O : Set X} {g h : Field} {A : Prop} {b r : ℝ} {e d : Map} {x : X}

theorem metric_deriv_eq (hg : Datum O b r g) (hh : Datum O b r h) (hx : x ∈ cap b r)
    (hj : jet g x = jet h x) :
    fderiv ℝ (metric g) x = fderiv ℝ (metric h) x := by
  refine axis_ext fun a => axis_ext fun i => axis_ext fun j => ?_
  rw [jet_metric hg.openSet hg.smooth (hg.contains hx),
    jet_metric hh.openSet hh.smooth (hh.contains hx),hj]

namespace Harmonic

variable (p : Harmonic O b r g A e) (q : Harmonic O b r h A d)
    (hg : Datum O b r g) (hh : Datum O b r h)
    (hv : EqOn g h (cap b r)) (hj : EqOn (jet g) (jet h) (cap b r))
include p q hv

theorem same_value (hx : x ∈ cap 0 r) : changed g e x = changed h d x := by
  rw [p.pull_cap hx,q.pull_cap hx]
  exact hv (cap_point.mpr (by simpa only [mem_closedBall,dist_zero_right] using hx.2))

include hg hh hj

theorem same_jet (hx : x ∈ cap 0 r) : jet (changed g e) x = jet (changed h d) x := by
  have hx' := p.inv_mem hx
  have h₀ := hv hx'
  have h₁ := hj hx'
  have h₂ := p.same_second q.toCoordinates hx' h₀ h₁ (hg.admissible_on hx').2.1
  have ht := metric_deriv_eq hg hh hx' h₁
  have he : d.symm x = e.symm x := (q.inv_cap hx).trans (p.inv_cap hx).symm
  have hm : metric g (e.symm x) = metric h (e.symm x) :=
    congrArg (fun z : Sym 4 => RicciCoordinates.form z.val) h₀
  funext a
  apply Subtype.ext
  ext i j
  rw [← jet_metric e.open_target (p.changed_smooth hg) (p.target hx),
    ← jet_metric d.open_target (q.changed_smooth hh) (q.target hx),
    (p.pullback hg).metric_deriv (p.zone_cap hg hx),
    (q.pullback hh).metric_deriv (q.zone_cap hh hx),
    p.inv_deriv hx,q.inv_deriv hx,p.inv_second hx,p.inv_second hx,
    q.inv_second hx,q.inv_second hx,he,h₂,ht,hm]

end Harmonic
end Curvature.Registration.Gauge
