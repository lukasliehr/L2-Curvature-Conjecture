import Curvature.Sharp.OffDiagonal

/-!
# Summing leaf-independent comparison matrices

A pointwise comparison passes through either a literal supremum or
an extended Lᵖ seminorm. The latter is taken on the chosen measure
space, which may be completed. All bounds hold for infinite sums.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Sharp.HeatComparison

variable {I : Type*}

def Preserves (P : (I → ℝ≥0∞) → Prop) (Z : (I → ℝ≥0∞) → ℝ≥0∞) : Prop :=
  ∀ (f : I → ℝ≥0∞) (g : ℕ → I → ℝ≥0∞) (m : ℕ → ℝ≥0∞), (∀ k, P (g k)) →
    (∀ t, f t ≤ ∑' k, m k * g k t) → Z f ≤ ∑' k, m k * Z (g k)

theorem literal_preserves : Preserves (I := I) (fun _ => True) (fun f => ⨆ t, f t) := by
  intro f g m _ h
  exact iSup_le fun t => (h t).trans
    (ENNReal.tsum_le_tsum (fun k => mul_le_mul_right (le_iSup (g k) t) _))

theorem mixed_preserves [MeasurableSpace I] (μ : Measure I) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    Preserves (fun f : I → ℝ≥0∞ => Measurable f) (fun f => eLpNorm f q μ) := by
  intro f g m hg h
  have hs := (Heat.nonnegative_sums μ hq (f := fun k t => m k * g k t)
    (fun k => measurable_const.mul (hg k))).2
  refine le_trans (eLpNorm_mono_enorm (g := fun t => ∑' k, m k * g k t)
    (fun t => by simpa only [enorm_eq_self] using h t)) (hs.trans_eq ?_)
  exact tsum_congr fun k => extended_norm_scale (hg k).aemeasurable _ _

theorem column {P : (I → ℝ≥0∞) → Prop} {Z : (I → ℝ≥0∞) → ℝ≥0∞}
    (hZ : Preserves P Z) {m : ℕ → ℕ → ℝ≥0∞} {B : ℝ≥0∞}
    (hb : ∀ k, (∑' j, m j k) ≤ B) {f g : ℕ → I → ℝ≥0∞}
    (hg : ∀ k, P (g k)) (h : ∀ t j, f j t ≤ ∑' k, m j k * g k t) :
    (∑' j, Z (f j)) ≤ B * ∑' k, Z (g k) := by
  refine (ENNReal.tsum_le_tsum (fun j => hZ _ g (m j) hg (fun t => h t j))).trans ?_
  rw [ENNReal.tsum_comm,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left (hb k) _

open Heat (Profiles)
open OffDiagonal (C₁ one_le_C₁)

def D (K : ℝ) (r : ℕ) := C₁ K r * (3+2*√2)
def cost (K : ℝ) (r : ℕ) (p : Profiles) := max 1 (max (D K r * p.K₀) (D K r * p.K₀'))

theorem one_le_cost (K : ℝ) (r : ℕ) (p : Profiles) : 1 ≤ cost K r p := le_max_left _ _

variable {K : ℝ} {r : ℕ} (p : Profiles)

theorem combine {a b d : ℝ≥0∞}
    (ha : a ≤ ENNReal.ofReal p.K₀ * b) (hb : b ≤ ENNReal.ofReal p.K₀' * a)
    (hd : d ≤ ENNReal.ofReal (D K r) * b) (hb' : b ≤ ENNReal.ofReal (D K r) * d) :
    (ENNReal.ofReal (cost K r p))⁻¹ * a ≤ d ∧ d ≤ ENNReal.ofReal (cost K r p) * a := by
  have hD : 0 ≤ D K r := mul_nonneg (zero_le_one.trans (one_le_C₁ K r)) (by positivity)
  have hc : ENNReal.ofReal (cost K r p) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le (one_le_cost K r p))).ne'
  constructor
  · have hh := ha.trans (mul_le_mul_right hb' _)
    rw [← mul_assoc,mul_comm (ENNReal.ofReal p.K₀),← ENNReal.ofReal_mul hD] at hh
    have hu : D K r * p.K₀ ≤ cost K r p := (le_max_left _ _).trans (le_max_right _ _)
    refine (mul_le_mul_right (hh.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hu) _)) _).trans_eq ?_
    rw [← mul_assoc,ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top,one_mul]
  · have hh := hd.trans (mul_le_mul_right hb _)
    rw [← mul_assoc,← ENNReal.ofReal_mul hD] at hh
    have hu : D K r * p.K₀' ≤ cost K r p := (le_max_right _ _).trans (le_max_right _ _)
    exact hh.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hu) _)

end Curvature.Sharp.HeatComparison
