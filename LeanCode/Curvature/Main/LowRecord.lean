import Curvature.Main.Preparation

/-!
# Low record at real bounds on the initial data

Definition 137.42 (`st:xt-208:low-record`). No datum or development
is involved in the definition of the time and size constants.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal
noncomputable section

namespace Curvature.Main

universe u v w z a b

set_option linter.checkUnivs false in
structure LowRecord where
  W : Preparation.{u,v,w,z,a,b}
  M : ℝ
  v : ℝ
  nonnegative : 0 ≤ M
  positive : 0 < v

def Preparation.low (W : Preparation.{u,v,w,z,a,b}) {M v₀ : ℝ} (hM : 0 ≤ M) (hv : 0 < v₀) :
    LowRecord.{u,v,w,z,a,b} := ⟨W,M,v₀,hM,hv⟩

namespace LowRecord
variable (L : LowRecord)

abbrev S := L.W.S
def K₀ := 38*L.S.CR*L.M + 1
def vStar := L.v/(2*L.S.CV)

theorem K₀_ge : 1 ≤ L.K₀ :=
  le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) L.S.CR_pos.le) L.nonnegative)

theorem K₀_nonneg : 0 ≤ L.K₀ := zero_le_one.trans L.K₀_ge
theorem vStar_pos : 0 < L.vStar := div_pos L.positive (mul_pos (by norm_num) L.S.CV_pos)

def T₀ := L.S.T L.K₀_nonneg L.vStar_pos
def C := max 1 (max (228*L.S.CR*L.M) (L.S.CV/L.v))

theorem T₀_pos : 0 < L.T₀ := L.S.T_pos _ _
theorem C_ge : 1 ≤ L.C := le_max_left _ _
theorem C_pos : 0 < L.C := zero_lt_one.trans_le L.C_ge
theorem pair_le : 228*L.S.CR*L.M ≤ L.C := (le_max_left _ _).trans (le_max_right _ _)
theorem ratio_le : L.S.CV/L.v ≤ L.C := (le_max_right _ _).trans (le_max_right _ _)

theorem initial_small {p x : ℝ≥0∞} (hp : p ≤ ENNReal.ofReal L.M) (hx : x ≤ 19*p) :
    2*L.S.CR*x.toReal < L.K₀ := by
  have hh := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by norm_num : (19:ℝ≥0∞) ≠ ⊤) ENNReal.ofReal_ne_top)
    (hx.trans (mul_le_mul_right hp _))
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal L.nonnegative] at hh
  norm_num only [ENNReal.toReal_ofNat] at hh
  unfold K₀
  linarith only [mul_le_mul_of_nonneg_left hh L.S.CR_pos.le]

theorem initial_large {x : ℝ≥0∞} (hx : ENNReal.ofReal L.v ≤ x) (hf : x < ⊤) :
    L.vStar ≤ x.toReal / (2*L.S.CV) := by
  have hh := ENNReal.toReal_mono hf.ne hx
  rw [ENNReal.toReal_ofReal L.positive.le] at hh
  exact div_le_div_of_nonneg_right hh (mul_nonneg (by norm_num) L.S.CV_pos.le)

theorem sum_bound {p x y d : ℝ≥0∞} (hp : p ≤ ENNReal.ofReal L.M) (hx : x ≤ 19*p)
    (hy : y ≤ ENNReal.ofReal L.S.CR * x) (hd : d ≤ ENNReal.ofReal (11*L.S.CR) * x) :
    y + d ≤ ENNReal.ofReal L.C := by
  refine (add_le_add hy hd).trans ?_
  rw [← add_mul,← ENNReal.ofReal_add L.S.CR_pos.le (mul_nonneg (by norm_num) L.S.CR_pos.le)]
  refine (mul_le_mul_right (hx.trans (mul_le_mul_right hp _)) _).trans ?_
  have h := L.S.CR_pos
  rw [← ENNReal.ofReal_ofNat (n := 19),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 19),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [L.pair_le])

theorem volume_bound {x : ℝ≥0∞} (hx : ENNReal.ofReal L.v ≤ x) :
    ENNReal.ofReal L.C⁻¹ ≤ ENNReal.ofReal L.S.CV⁻¹ * x := by
  refine le_trans ?_ (mul_le_mul_right hx _)
  rw [← ENNReal.ofReal_mul (inv_pos.mpr L.S.CV_pos).le]
  have hi := (inv_le_inv₀ L.C_pos (div_pos L.S.CV_pos L.positive)).mpr L.ratio_le
  rw [inv_div,div_eq_inv_mul] at hi
  exact ENNReal.ofReal_le_ofReal hi

end LowRecord
end Curvature.Main
