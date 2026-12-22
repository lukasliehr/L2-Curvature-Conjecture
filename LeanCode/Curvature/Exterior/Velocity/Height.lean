import Curvature.Exterior.Velocity.Christoffel
import Curvature.Exterior.Velocity.Equation
import Curvature.Exterior.Velocity.Height.Time
import Curvature.Exterior.Velocity.Length

/-!
# Time orientation and height in a comparison chart

Lemma 70.7 (`st:fd094-1:velocity`). The time derivative of the
height error is the lapse times the time component of the velocity
minus one. Its uniform bound includes both endpoints. The height
error itself vanishes on the initial cap.
-/

open Metric Set
open scoped Matrix.Norms.L2Operator

namespace Curvature.Exterior.Comparison

open Einstein (X SpatialVector point spacePart metric)
open Einstein.BottomConstraints (mem_domain)
open Sobolev (axis)
open Velocity (heightConstant heightThreshold time_estimate)

variable {p : Parameters} {η τ M L : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} (d : Comparison p η f j c τ M C)
    (hL : 0 < L)
    (hV : ∀ t ∈ Icc 0 (width f j), ∀ y ∈ ball (0 : SpatialVector) (1/2),
      ‖d.V (point t y) - axis 0‖ ≤ L * (η + f.amplitude j * t))
    (hη : η ≤ heightThreshold L p.K M (C 0))
    {t : ℝ} (ht : t ∈ Icc 0 (width f j)) {y : SpatialVector} (hy : y ∈ ball (0 : SpatialVector) (1/2))

include hL hV hη ht hy

theorem time_column :
    1/2 ≤ d.V (point t y) 0 ∧
      |(f.scaled (radius j) c).n (point t y) * d.V (point t y) 0 - 1| ≤
        heightConstant L p.K M (C 0) * (f.amplitude j + η^2) ∧
      metric d.G (d.F (point t y)) (d.V (point t y)) (axis 0) ≤ -1/4 := by
  have hx : point t y ∈ source f j := mem_domain.mpr ⟨ht,hy⟩
  have hp := physical (c := c) hx
  have hd := d.input.deviation_le hp.1 (spacePart (placement (radius j) c (point t y)))
  rw [Fields.lapse,Einstein.point_spacePart] at hd
  exact time_estimate hL p.size d.size (d.costs 0) ⟨d.input.small.1,hη⟩
    ⟨d.input.amplitude_nonneg j,d.input.amplitude_le j⟩ (ht.2.trans d.short)
    (d.metric_bound (d.map.maps hx)) (d.bounded _ hx) (d.unit hx) (hV t ht y hy)
    (d.input.lapse _ hp) hd

theorem height_estimate :
    1/2 ≤ d.V (point t y) 0 ∧
      |d.F (point t y) 0 - t| ≤ heightConstant L p.K M (C 0) * (f.amplitude j + η^2) * t ∧
      metric d.G (d.F (point t y)) (d.V (point t y)) (axis 0) ≤ -1/4 := by
  have h := d.time_column hL hV hη ht hy
  refine ⟨h.1,?_,h.2.2⟩
  let e (r : ℝ) := (f.scaled (radius j) c).n (point r y) * d.V (point r y) 0 - 1
  have hd (r) (hr : r ∈ Icc 0 (width f j)) :
      HasDerivWithinAt (fun s => d.F (point s y) 0 - s) (e r) (Icc 0 (width f j)) r := by
    let π : X →L[ℝ] ℝ := EuclideanSpace.proj 0
    exact (π.hasFDerivAt.comp_hasDerivWithinAt r (d.hasDerivWithin_F hr hy)).sub
      (hasDerivAt_id' r).hasDerivWithinAt
  have hb (r) (hr : r ∈ Icc 0 (width f j)) :
      ‖e r‖ ≤ heightConstant L p.K M (C 0) * (f.amplitude j + η^2) := by
    rw [Real.norm_eq_abs]
    exact (d.time_column hL hV hη hr hy).2.1
  have he := (convex_Icc 0 (width f j)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb (left_mem_Icc.mpr d.positive.le) ht
  simpa only [d.bottom y hy,Einstein.point_time,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1]
    using he

end Curvature.Exterior.Comparison
