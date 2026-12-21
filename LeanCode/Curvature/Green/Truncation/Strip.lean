import Curvature.Green.Truncation.SmallSet

/-!
# A single dyadic strip of the weighted estimate

For `st:green:truncation-bounds`, subtract the two upper truncations
of the squared length. The resulting energy is confined to the
adjacent lower strip. The half-open endpoints are fixed by the
strict differential indicators.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Green
open Hilbert Hilbert.ManifoldEnergy
open Harmonic (X volumeMeasure)

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} {hg : IsRiemannian I g} {S : ℝ}

def strip {α : Type*} (z : α → ℝ) (a : ℝ) : Set α :=
  z ⁻¹' Ioc a (2*a)

variable {h : SobolevBound hg S} {f : Source hg} {a : ℝ} {z d : M → ℝ}

theorem strip_test (u : Space h)
    (hu : ⇑u.value =ᵐ[volumeMeasure hg] fun x => z x ^ 2)
    (hz : ∀ x, 0 ≤ z x) (ha : 0 < a) :
    ∃ v : Space h, (∀ᵐ x ∂volumeMeasure hg, a < z x → v.value x = 3*a^2/4) ∧
      ⇑v.differential =ᵐ[volumeMeasure hg] (strip z (a/2)).indicator u.differential := by
  obtain ⟨v,hv,hv'⟩ := cap u hu (sq_nonneg a)
  obtain ⟨w,hw,hw'⟩ := cap u hu (sq_nonneg (a/2))
  refine ⟨v-w,?_,?_⟩
  · filter_upwards [value_sub v w,hv,hw] with x hx hy ht hax
    rw [hx,hy,ht,min_eq_right (pow_le_pow_left₀ ha.le hax.le _),
      min_eq_right (pow_le_pow_left₀ (by positivity) (show a/2 ≤ z x by linarith) _)]
    ring
  filter_upwards [differential_sub v w,hv',hw'] with x hx hy ht
  have he : x ∈ strip z (a/2) ↔ a/2 < z x ∧ z x ≤ a := by
    change a/2 < z x ∧ z x ≤ 2*(a/2) ↔ _
    rw [show 2*(a/2) = a by ring]
  have h₁ := pow_le_pow_iff_left₀ (hz x) ha.le (by decide : (2:ℕ) ≠ 0)
  have h₂ := pow_le_pow_iff_left₀ (hz x) (show 0 ≤ a/2 by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [hx,hy,ht]
  simp only [Set.indicator,mem_setOf_eq,h₁,h₂,he]
  rcases le_or_gt (z x) (a/2) with h|h
  · simp [h,not_lt.mpr h,show z x ≤ a by linarith]
  · simp [h,not_le.mpr h]

theorem differential_square (v : Space h) :
    ENNReal.ofReal (‖v‖ ^ 2) = ∫⁻ x, ‖v.differential x‖ₑ ^ 2 ∂volumeMeasure hg := by
  rw [← v.norm_differential,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,Lp.enorm_def,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)]
  norm_num only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat,one_div]
  rw [one_div]
  simpa only [Nat.cast_ofNat] using ENNReal.rpow_inv_natCast_pow (by decide : (2:ℕ) ≠ 0)
    (∫⁻ x, ‖v.differential x‖ₑ ^ 2 ∂volumeMeasure hg)

theorem strip_energy (u v : Space h) (hm : Measurable z)
    (hd : ∀ᵐ x ∂volumeMeasure hg, ‖u.differential x‖ ^ 2 ≤ 4 * z x ^ 2 * d x ^ 2)
    (hv : ⇑v.differential =ᵐ[volumeMeasure hg] (strip z (a/2)).indicator u.differential)
    (ha : 0 < a) :
    ENNReal.ofReal (‖v‖ ^ 2) ≤ ENNReal.ofReal (4 * a ^ 2) *
      ∫⁻ x in strip z (a/2), ‖d x‖ₑ ^ 2 ∂volumeMeasure hg := by
  have hs : MeasurableSet (strip z (a/2)) := measurableSet_Ioc.preimage hm
  rw [differential_square,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator hs]
  apply lintegral_mono_ae
  filter_upwards [hd,hv] with x hx hy
  by_cases he : x ∈ strip z (a/2)
  · have hh : a/2 < z x ∧ z x ≤ 2*(a/2) := he
    have hz : z x ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by linarith [hh.1]) (by linarith [hh.2]) _
    have hb := hx.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg _))
    rw [hy,indicator_of_mem he,indicator_of_mem he]
    rw [← sq_abs (d x),← Real.norm_eq_abs] at hb
    simpa only [ENNReal.ofReal_mul (show 0 ≤ 4*a^2 by positivity),
      ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using ENNReal.ofReal_le_ofReal hb
  · simp [hy,he]

private theorem strip_constant {m c : ℝ} (ha : 0 < a)
    (h : (3*a^2/4)^2 * m ≤ S^2 * c^2) :
    (2*a)^2 * (3*S^4*m) ≤ 64*S^6/(3*a^2) * c^2 := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left h (show 0 ≤ 64*S^4 by positivity) using 1 <;> ring

theorem strip_weight (h : SobolevBound hg S) (hf : UnitSource f)
    {U : M → ℝ} (hu : ⇑(inverse h f).value =ᵐ[volumeMeasure hg] U)
    (u : Space h) (hq : ⇑u.value =ᵐ[volumeMeasure hg] fun x => z x ^ 2)
    (hz : ∀ x, 0 ≤ z x) (hm : Measurable z)
    (hd : ∀ᵐ x ∂volumeMeasure hg, ‖u.differential x‖ ^ 2 ≤ 4 * z x ^ 2 * d x ^ 2)
    (ha : 0 < a) :
    (∫⁻ x in strip z a, ‖U x * z x‖ₑ ^ 2 ∂volumeMeasure hg) ≤
      ENNReal.ofReal (256/3 * S^6) * ∫⁻ x in strip z (a/2), ‖d x‖ₑ ^ 2 ∂volumeMeasure hg := by
  obtain ⟨v,hv,hv'⟩ := strip_test u hq hz ha
  let D := {x | a < z x}
  have hm' : MeasurableSet (strip z a) := measurableSet_Ioc.preimage hm
  obtain ⟨hD,hl⟩ := energy_level_sq (D := D) v
    (show 0 < 3*a^2/4 by positivity)
    (by filter_upwards [hv] with x hx hax using (hx hax).ge)
  let μ := volumeMeasure hg
  calc
    _ ≤ ∫⁻ x in strip z a, ENNReal.ofReal ((2*a)^2) * ‖U x‖ₑ ^ 2 ∂μ := by
      refine setLIntegral_mono' hm' (fun x hx => ?_)
      rw [enorm_mul,mul_pow,mul_comm,Real.enorm_of_nonneg (hz x),
        ← ENNReal.ofReal_pow (hz x)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (hz x) (show z x ≤ 2*a from hx.2) _)) _
    _ ≤ ENNReal.ofReal ((2*a)^2 * (3*S^4*(μ.real D)^(1/3:ℝ))) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_right ((lintegral_mono_set (show strip z a ⊆ D from fun _ hx => hx.1)).trans
        (inverse_moments h hf hu hD).1) _
    _ ≤ ENNReal.ofReal (64*S^6/(3*a^2) * ‖v‖^2) :=
      ENNReal.ofReal_le_ofReal (strip_constant ha hl)
    _ ≤ ENNReal.ofReal (64*S^6/(3*a^2)) * (ENNReal.ofReal (4*a^2) *
          ∫⁻ x in strip z (a/2), ‖d x‖ₑ ^ 2 ∂μ) := by
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_right (strip_energy u v hm hd hv' ha) _
    _ = _ := by
      rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
      have he : 64*S^6/(3*a^2) * (4*a^2) = 256/3*S^6 := by field_simp; ring
      rw [he]

end Curvature.Green
