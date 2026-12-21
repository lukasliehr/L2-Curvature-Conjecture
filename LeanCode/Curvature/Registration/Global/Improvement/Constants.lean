import Curvature.Registration.Global.Scales
import Curvature.Registration.Global.Volume
import Curvature.Registration.Family.Member.Scaling

/-!
# Uniform constants for improving the provisional bounds

Proposition 120.26 (`st:global-maximal:improvement`). All constants are
functions of the fixed scales. Only the radius in the time formula uses
the two provisional bounds.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Global.Scales

open Extension.Classical (Choices Setup)

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ}
    (S : Scales s cStar Cext M η)

def CR := max 1 (√(S.F.CE * S.F.N))

def CV := S.F.CV S.cΩ

def cT := min S.cΩ (8 * S.F.C₂)⁻¹

theorem CR_ge : 1 ≤ S.CR := le_max_left _ _
theorem CR_pos : 0 < S.CR := zero_lt_one.trans_le S.CR_ge
theorem CV_ge : 1 ≤ S.CV := S.F.CV_ge S.cΩ
theorem CV_pos : 0 < S.CV := zero_lt_one.trans_le S.CV_ge
theorem cT_pos : 0 < S.cT :=
  lt_min S.cΩ_pos (inv_pos.mpr (mul_pos (by norm_num) S.F.C₂_pos))

theorem CR_sq : S.F.CE * S.F.N ≤ S.CR^2 :=
  (Real.sqrt_le_iff.mp (show √(S.F.CE * S.F.N) ≤ S.CR from le_max_right _ _)).2

variable (hK : 0 ≤ K) (hv : 0 < v₀)

def T := S.cT * S.r hK hv

theorem T_pos : 0 < S.T hK hv := mul_pos S.cT_pos (S.r_pos hK hv)

theorem T_bounds {t : ℝ} (ht : t ≤ S.T hK hv) :
    t ≤ S.cΩ * S.r hK hv ∧ 2 * S.F.C₂ * t ≤ S.r hK hv / 4 := by
  have hr := S.r_pos hK hv
  have hc : 0 < 8 * S.F.C₂ := mul_pos (by norm_num) S.F.C₂_pos
  refine ⟨ht.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le),?_⟩
  have hb : t ≤ (8*S.F.C₂)⁻¹ * S.r hK hv :=
    ht.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le)
  rw [le_inv_mul_iff₀ hc] at hb
  linarith only [hb]

end Curvature.Registration.Global.Scales
