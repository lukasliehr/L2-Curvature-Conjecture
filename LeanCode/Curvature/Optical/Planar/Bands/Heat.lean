import Curvature.Optical.Planar.Bands.Time

/-!
# Real heat operators and the two fixed-time measures

For `st:planar:norms` (N4), use integer heat indices on the actual
tensor forms. The nonnegative enumeration starts at the low cutoff
of index −1. The planar Besov length uses Lebesgue measure inside
each summand.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Planar.Bands
open Sharp.Frame (Leaf)
open Heat (Profiles)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 700000

variable {K : ℝ} (p : Profiles) (L : Leaf K)

def Q (r : ℕ) (j : ℤ) := Sharp.Bands.op L r (Heat.Profile.symbol p.n j)
def P (r : ℕ) (j : ℤ) := Sharp.Bands.op L r (Heat.Profile.symbol (Heat.Profile.band p.n) j)

theorem P_eq (r : ℕ) (j : ℤ) : P p L r j = Q p L r j - Q p L r (j-1) := by
  rw [P,Heat.Profile.band_symbol p.moments j,map_sub]
  rfl

variable {r : ℕ}

theorem Q_real (x : L.Pivot r) (j : ℤ) :
    Sharp.Bands.iso L r (Q p L r j x) =
      ((L.bundle r).realForm L.P).flow.Q p.n j (Sharp.Bands.iso L r x) :=
  ((Sharp.Bands.iso L r).apply_symm_apply _).trans
    (DFunLike.congr_fun (((L.bundle r).realForm L.P).low_high p.moments j).1.symm _)

theorem P_real (x : L.Pivot r) (j : ℤ) :
    Sharp.Bands.iso L r (P p L r j x) =
      ((L.bundle r).realForm L.P).flow.P p.n j (Sharp.Bands.iso L r x) :=
  ((Sharp.Bands.iso L r).apply_symm_apply _).trans
    (DFunLike.congr_fun (((L.bundle r).realForm L.P).low_high p.moments j).2.symm _)

theorem heat_zero (x : L.Pivot r) : Sharp.Bands.heat L p 0 x = Q p L r (-1) x := rfl
theorem heat_succ (x : L.Pivot r) (j : ℕ) : Sharp.Bands.heat L p (j+1) x = P p L r j x := rfl

def dx (x : L.Pivot r) (j : ℕ) := ‖L.read r (Sharp.Bands.heat L p j x)‖ₑ

def fixedHeat (x : L.Pivot r) := ∑' j, dx p L x j

theorem fixedHeat_eq (x : L.Pivot r) :
    fixedHeat p L x = ‖L.read r (Q p L r (-1) x)‖ₑ +
      ∑' j : ℕ, ‖L.read r (P p L r j x)‖ₑ := by
  rw [fixedHeat,tsum_eq_zero_add' ENNReal.summable]
  rfl

theorem dx_le (x : L.Pivot r) (j : ℕ) :
    dx p L x j ≤ ENNReal.ofReal (√K) * Sharp.Bands.a L p x j := by
  rw [dx,Sharp.Bands.a,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (L.read_bound _ _)

theorem area_le (x : L.Pivot r) (j : ℕ) :
    Sharp.Bands.a L p x j ≤ ENNReal.ofReal (√K) * dx p L x j := by
  rw [dx,Sharp.Bands.a,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have he := L.unread_bound r (L.read r (Sharp.Bands.heat L p j x))
  rwa [ContinuousLinearEquiv.symm_apply_apply] at he

theorem compare_left {a b : ℝ≥0∞} (hK : 0 < K) (h : a ≤ ENNReal.ofReal (√K) * b) :
    (ENNReal.ofReal (√K))⁻¹ * a ≤ b := by
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr
    (Real.sqrt_pos.mpr hK)).ne' ENNReal.ofReal_ne_top,one_mul]

theorem fixed_comparison (x : L.Pivot r) :
    (ENNReal.ofReal (√K))⁻¹ * fixedHeat p L x ≤ Sharp.HeatComparison.fixedHeat p L x ∧
    Sharp.HeatComparison.fixedHeat p L x ≤ ENNReal.ofReal (√K) * fixedHeat p L x := by
  rw [Sharp.HeatComparison.fixedHeat_eq,fixedHeat]
  constructor
  · apply compare_left L.P.pos
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum (dx_le p L x)
  · rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum (area_le p L x)

end Curvature.Optical.Planar.Bands
