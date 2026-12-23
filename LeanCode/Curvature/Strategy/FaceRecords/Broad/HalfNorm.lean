import Curvature.Interpolation.Lower
import Curvature.Optical.InitialCap.Expansion.Components
import Curvature.Optical.Planar.Graph
import Curvature.Strategy.Provisional.CapNorms

/-!
# The half norm of a cap field bounds its area norm

For the directional bounds of `st:fd152-2:angular`. The normalization of the quadratic
interpolation functional gives `c_{1/2} = ∫_0^∞ dz/(1+z²) = π/2 ≥ 1`, so the norm of the space
between `L²` and the graph space dominates the `L²` norm.
-/

open MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Interpolation

/-- The normalization at `s = 1/2`. -/
theorem c_half : c (1/2) = π/2 := by
  have h : kernel (1/2) = fun t : ℝ => (1 + t^2)⁻¹ := funext fun t => by
    rw [kernel,show (1:ℝ) - 2*(1/2) = 0 by norm_num,Real.rpow_zero,one_div]
  rw [c,h,integral_Ioi_inv_one_add_sq,Real.arctan_zero,sub_zero]

theorem one_le_c_half : 1 ≤ c (1/2) := by
  rw [c_half]
  linarith [Real.two_le_pi]

end Curvature.Interpolation

namespace Curvature.Strategy.Provisional

open Heat.Plane (Comparable)
open Optical
open Optical.InitialCap (areaNorm area_list)
open Optical.Bootstrap.CapFields (half)
open Sharp (X)
open Sharp.Frame (Leaf)
open scoped Sharp.Frame.Leaf

set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 750000

/-- The norm between the pivot and the graph space at `s = 1/2` dominates the norm of the pivot. -/
theorem pivot_le_half {K : ℝ} {M : ℝ≥0∞} (L : Leaf K M) (r : ℕ) (u : L.Pivot r) :
    ‖u‖ₑ ≤ (L.pair r).size (1/2) u := by
  have h₁ : ENNReal.ofReal (√(Interpolation.c (1/2))) * ‖u‖ₑ ≤ (L.pair r).size (1/2) u :=
    Interpolation.Pair.lower_norm (L.include₁_injective r) (L.include₁_bound r)
      ⟨by norm_num,by norm_num⟩ u
  have h₂ : (1:ℝ≥0∞) ≤ ENNReal.ofReal (√(Interpolation.c (1/2))) :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_sqrt.mpr Interpolation.one_le_c_half)
  exact (le_mul_of_one_le_left (zero_le) h₂).trans h₁

/-- `‖F‖_{L²(dA)} ≤ ‖F‖_{H^{1/2}}` for every field on a plane. -/
theorem areaNorm_le_half {K : ℝ} (P : Comparable K) {q : ℕ} (F : Bootstrap.Field q) :
    areaNorm P 2 F ≤ half P F := by
  classical
  rw [area_list,half]
  by_cases h : MemLp ((Bootstrap.Root.leaf P).list F) 2 (Bootstrap.Root.leaf P).P.μ
  · rw [Planar.fractional,dif_pos h]
    exact (Lp.enorm_toLp h).symm.trans_le (pivot_le_half (Bootstrap.Root.leaf P) _ (h.toLp _))
  · rw [Planar.fractional_outside _ _ _ h]
    exact le_top

end Curvature.Strategy.Provisional
