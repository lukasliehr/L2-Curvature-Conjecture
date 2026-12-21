import Curvature.Calculus.LayerCake
import Curvature.Calculus.Powers
import Curvature.Green.Truncation.Level

/-!
# Sharp small-set moments from the distribution bound

For `st:green:truncation-bounds`, split the layer-cake integral at
the crossing of the volume bound and the inverse-cubic bound. Both
parts are nonnegative, so the estimate also establishes finiteness.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Green

variable {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {U : M → ℝ} {a p S : ℝ} {D : Set M}

theorem moment_split (hu : AEMeasurable U μ)
    (hl : ∀ t : ℝ, 0 < t → μ {x | t < ‖U x‖} ≤ ENNReal.ofReal (S ^ 6 / t ^ 3))
    (hD : μ D < ⊤) (hp : p ∈ Ioo (0:ℝ) 3) (ha : 0 < a) :
    (∫⁻ x in D, ‖U x‖ₑ ^ p ∂μ) ≤ ENNReal.ofReal
      (p * (a ^ p / p * μ.real D + a ^ (-(3-p)) / (3-p) * S ^ 6)) := by
  let L (t : ℝ) := ENNReal.ofReal (t ^ (p-1)) * μ.restrict D {x | t < ‖U x‖}
  have hp' := hp.1
  have hq : 0 < 3-p := sub_pos.mpr hp.2
  have h₁ : (∫⁻ t in Ioc 0 a, L t) ≤ ENNReal.ofReal (a ^ p / p * μ.real D) := by
    calc
      _ ≤ ∫⁻ t in Ioc 0 a, ENNReal.ofReal (t ^ (p-1)) * μ D := by
        apply lintegral_mono
        intro t
        exact mul_le_mul_right ((measure_mono (subset_univ _)).trans_eq
          (Measure.restrict_apply_univ D)) _
      _ = _ := by
        rw [lintegral_mul_const' _ _ hD.ne,(power_integral_endpoints hp' ha.le).1,
          ENNReal.ofReal_rpow_of_pos ha,ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_div_of_pos hp',Measure.real,ENNReal.ofReal_toReal hD.ne]
  have h₂ : (∫⁻ t in Ioi a, L t) ≤ ENNReal.ofReal (a ^ (-(3-p)) / (3-p) * S ^ 6) := by
    calc
      _ ≤ ∫⁻ t in Ioi a, ENNReal.ofReal (t ^ (-(3-p)-1)) * ENNReal.ofReal (S ^ 6) := by
        refine setLIntegral_mono' measurableSet_Ioi (fun t ht => ?_)
        have ht' : 0 < t := ha.trans ht
        have hμ : μ.restrict D {x | t < ‖U x‖} ≤ ENNReal.ofReal (S ^ 6 / t ^ 3) :=
          (Measure.restrict_le_self _).trans (hl t ht')
        refine (mul_le_mul_right hμ _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show -(3-p)-1 = p-1-(3:ℕ) by norm_num; ring,
          Real.rpow_sub ht' (p-1) (3:ℕ),Real.rpow_natCast]
        ring
      _ = _ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,power_integral_tail hq ha,
          ENNReal.ofReal_rpow_of_pos ha,ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_div_of_pos hq]
  rw [layer_cake hu.restrict hp',← Ioc_union_Ioi_eq_Ioi ha.le,
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
    ENNReal.ofReal_mul hp'.le,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact mul_le_mul_right (add_le_add h₁ h₂) _

theorem moments_pos (hu : AEMeasurable U μ)
    (hl : ∀ t : ℝ, 0 < t → μ {x | t < ‖U x‖} ≤ ENNReal.ofReal (S ^ 6 / t ^ 3))
    (hD : μ D < ⊤) (hm : 0 < μ.real D) (hs : 0 < S) :
    (∫⁻ x in D, ‖U x‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal (3 * S ^ 4 * (μ.real D) ^ (1 / 3 : ℝ)) ∧
    (∫⁻ x in D, ‖U x‖ₑ ∂μ) ≤ ENNReal.ofReal (3 / 2 * S ^ 2 * (μ.real D) ^ (2 / 3 : ℝ)) := by
  let m := (μ.real D) ^ (1 / 3 : ℝ)
  let a := S ^ 2 / m
  have hm' : 0 < m := Real.rpow_pos_of_pos hm _
  have ha : 0 < a := div_pos (by positivity) hm'
  have he : μ.real D = m ^ 3 := (cube_root_cube hm.le).symm
  have he' : (μ.real D) ^ (2 / 3 : ℝ) = m ^ 2 := by
    rw [show (2 / 3 : ℝ) = 1/3 * (2:ℕ) by norm_num,Real.rpow_mul_natCast hm.le]
  constructor
  · have hh := moment_split hu hl hD (show (2:ℝ) ∈ Ioo 0 3 by constructor <;> norm_num) ha
    norm_num [Real.rpow_neg ha.le] at hh
    rw [← show ENNReal.ofReal 2 = 2 by norm_num,← ENNReal.ofReal_mul (by norm_num)] at hh
    refine hh.trans_eq (congrArg ENNReal.ofReal ?_)
    change _ = 3 * S ^ 4 * m
    rw [he]
    dsimp [a]
    field_simp
    ring
  · have hh := moment_split hu hl hD (show (1:ℝ) ∈ Ioo 0 3 by constructor <;> norm_num) ha
    norm_num [Real.rpow_neg ha.le] at hh
    refine hh.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [he',he]
    dsimp [a]
    field_simp
    ring

end Curvature.Green
