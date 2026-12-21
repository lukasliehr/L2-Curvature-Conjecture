import Curvature.Introduction.Development.PhysicalLow
import Curvature.Registration.StripData.Physical

/-!
# The physical radius and its three estimates

Theorem 125.13 (`st:a2-registered-family:windows`). The radius
depends only on the two physical bounds and the prescribed small
size. All three estimates hold at the radius itself.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Family
open Green.LogLapse (lapseCost one_le_lapseCost)

def physicalRadius (K : ℝ) {v₀ : ℝ} (hv : 0 < v₀) (η : ℝ) :=
  min 1 (min ((η/(2+2*√(11*K)))^4)
    (min (η/(2+2*lapseCost K hv)) ((η/(2+2*K))^2)))

variable {K v₀ η r : ℝ}

theorem physicalRadius_pos (hK : 0 ≤ K) (hv : 0 < v₀) (hη : 0 < η) :
    0 < physicalRadius K hv η := by
  have ha := zero_lt_one.trans_le (one_le_lapseCost K hv)
  unfold physicalRadius
  positivity

theorem physicalRadius_le (K : ℝ) (hv : 0 < v₀) (η : ℝ) :
    physicalRadius K hv η ≤ 1 := min_le_left _ _

private theorem product_le {z : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hu : r ≤ η/(2+2*z)) : r*z ≤ η/2 := by
  rw [le_div_iff₀ (by positivity)] at hu
  linarith

theorem physical_bounds (hK : 0 ≤ K) (hv : 0 < v₀) (hη : 0 < η)
    (hr : 0 < r) (hu : r ≤ physicalRadius K hv η) :
    r^(1/4:ℝ) * √(11*K) ≤ η/2 ∧ r * lapseCost K hv ≤ η/2 ∧
    √(r/4) * K ≤ η/2 := by
  have ha := zero_le_one.trans (one_le_lapseCost K hv)
  rw [physicalRadius,le_min_iff,le_min_iff,le_min_iff] at hu
  refine ⟨product_le (by positivity) (Real.sqrt_nonneg _) ?_,product_le hr.le ha hu.2.2.1,
    product_le (Real.sqrt_nonneg _) hK ?_⟩
  · have h := Real.rpow_le_rpow hr.le hu.2.1 (show (0:ℝ) ≤ ((4:ℕ):ℝ)⁻¹ by positivity)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by decide)] at h
    simpa only [one_div,Nat.cast_ofNat] using h
  · exact Real.sqrt_le_iff.mpr ⟨by positivity,by linarith [hu.2.2.2]⟩

end Curvature.Registration.Family
