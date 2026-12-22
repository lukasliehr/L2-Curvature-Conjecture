import Curvature.Initial.SelectedNormal.Pointwise

/-!
# Exterior estimates in Cartesian and geometric volume

The uniform exterior derivative bound and its second norm
give the fourth norm. The metric coefficients are taken in
their global Euclidean norms and restricted only afterwards.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedNormal
open Annulus (CutoffInput Parameters)
open Extension.Classical (Choices Setup)
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Γ grad form field)
open Sobolev (classicalGradient Gradient axis)
open PacketInput (H2real)
open DiagonalCaps (H1real)
open ForcedStrip (Low)
open Continuity (frame length dV)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false
open SelectedCartesian (firstLength secondLength second core outer FirstBounds)
open ForcedStrip (Datum Types Phase)

open SelectedCartesian (core_open symbol_pair)

theorem fourth {E : Type*} [NormedAddCommGroup E] {f : Ambient → E} {A : ℝ}
    (ha : eLpNorm f 2 outer ≤ ENNReal.ofReal A) (hb : ∀ x ∈ coreᶜ, ‖f x‖ ≤ A) :
    eLpNorm f 4 outer ≤ ENNReal.ofReal A := by
  have he : eLpNorm (fun x => ‖f x‖ ^ 2) 2 outer = eLpNorm f 4 outer ^ 2 := by
    simpa only [Real.rpow_two,ENNReal.rpow_two,ENNReal.ofReal_ofNat,
      show (2:ℝ≥0∞) * 2 = 4 by norm_num] using
      eLpNorm_norm_rpow (μ := outer) (p := 2) f (by norm_num : (0:ℝ) < 2)
  apply Weighted.le_of_sq_eNorm
  rw [← he,sq (ENNReal.ofReal A)]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := f) ?_ 2).trans (mul_le_mul_right ha _)
  filter_upwards [ae_restrict_mem (μ := volume) core_open.measurableSet.compl] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)

def exteriorCost (Cm C : ℝ) :=
  max (2 * (648 * (C + Cm))) (2 * (648000 * (C + Cm + (C + Cm)^2)))

variable {c : Choices} {S : Setup c} {p : Parameters S} {C Cm CL A : ℝ} {D : CutoffInput p}
    {u : Inversion.Seed} {τ : Types} {P : Phase}
local notation "ε" => D.d.η.toReal
variable (r : Bounds.Regular D.g u) (w : Sphere)
local notation "M" => r.cartesian
local notation "V" => r.N w
local notation "Y" => r.cartesian.nabla V
local notation "F" => firstLength M V
local notation "Z" => secondLength M V
local notation "L" => Low.symbolLength D.g
local notation "T" => Low.symbols D.g
local notation "d₁" => classicalGradient V
local notation "d₂" => classicalGradient (classicalGradient V)
local notation "dΓ" => classicalGradient T

variable (hm : AuxiliaryMetric.Result D Cm) (hc : 1 ≤ C)
    (hn : FirstBounds outer (classicalGradient (r.N w)) C D.d.η.toReal)
    (hp : ∀ x ∈ coreᶜ, ‖classicalGradient (r.N w) x‖ ≤ C * D.d.η.toReal)

include hm in
theorem geometric {q : ℝ≥0∞} (hq : q = 2 ∨ q = 4) {f : Ambient → ℝ}
    (h : eLpNorm f q outer ≤ ENNReal.ofReal (A * ε)) :
    eLpNorm f q ((dV D.g).restrict coreᶜ) ≤ ENNReal.ofReal (2*A*ε) := by
  have hμ : (dV D.g).restrict coreᶜ ≤ ENNReal.ofReal ((2:ℝ)^((3:ℝ)/2)) • outer := by
    rw [outer,← Measure.restrict_smul]
    exact Measure.restrict_mono Subset.rfl (AuxiliaryMetric.measure hm.auxiliary hm.elliptic.2).2
  refine (eLpNorm_le_of_measure_le_smul hμ).trans ?_
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  refine mul_le_mul' ?_ h
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),← Real.rpow_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  conv_rhs => rw [← Real.rpow_one 2]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rcases hq with rfl|rfl <;> norm_num)

theorem mass_continuous : Continuous (mass r w) :=
  (Cap.gradient_smooth (SelectedCartesian.normal_smooth r w)).continuous.norm.add
    (AuxiliaryMetric.symbols_smooth D).continuous.norm

theorem outer_le : outer ≤ (volume : Measure Ambient) := Measure.restrict_le_self

include hm hc hn hp

theorem mass_bound {q : ℝ≥0∞} (hq : q = 2 ∨ q = 4) :
    eLpNorm (mass r w) q outer ≤ ENNReal.ofReal ((C + Cm)*ε) := by
  have hε : 0 ≤ ε := ENNReal.toReal_nonneg
  have hm' := zero_le_one.trans hm.one
  have hc' := zero_le_one.trans hc
  have h₁ : eLpNorm d₁ q outer ≤ ENNReal.ofReal (C * ε) := by
    rcases hq with rfl|rfl
    · exact hn.value
    exact fourth hn.value hp
  have h₂ : eLpNorm T q outer ≤ ENNReal.ofReal (Cm * ε) := by
    refine (eLpNorm_mono_measure _ outer_le).trans ?_
    rcases hq with rfl|rfl
    · exact (symbol_pair hm).1
    exact hm.four
  have hf := (Cap.gradient_smooth (SelectedCartesian.normal_smooth r w)).continuous.norm
  have hg := (AuxiliaryMetric.symbols_smooth D).continuous.norm
  rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  have he := eLpNorm_add_le (μ := outer) hf.aestronglyMeasurable hg.aestronglyMeasurable
    (show 1 ≤ q by rcases hq with rfl|rfl <;> norm_num)
  rw [eLpNorm_norm,eLpNorm_norm] at he
  exact he.trans (add_le_add h₁ h₂)

theorem mass_squared :
    eLpNorm (fun x => (mass r w x)^2) 2 outer ≤ ENNReal.ofReal ((C + Cm)^2*ε) := by
  have hε : 0 ≤ ε := ENNReal.toReal_nonneg
  have hm' := zero_le_one.trans hm.one
  have hc' := zero_le_one.trans hc
  have he : eLpNorm (fun x => (mass r w x)^2) 2 outer = eLpNorm (mass r w) 4 outer ^ 2 := by
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs,ENNReal.rpow_two,ENNReal.ofReal_ofNat,
      show (2:ℝ≥0∞) * 2 = 4 by norm_num] using
      eLpNorm_norm_rpow (μ := outer) (p := 2) (mass r w) (by norm_num : (0:ℝ) < 2)
  rw [he]
  refine (pow_le_pow_left₀ zero_le (mass_bound r w hm hc hn hp (.inr rfl)) 2).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity),mul_pow]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by
    rw [sq]; exact mul_le_of_le_one_left hε (Annulus.Auxiliary.size_one D)) (sq_nonneg _))

theorem majorant_bound :
    eLpNorm (majorant r w) 2 outer ≤ ENNReal.ofReal ((C + Cm + (C + Cm)^2)*ε) := by
  have hε : 0 ≤ ε := ENNReal.toReal_nonneg
  have hm' := zero_le_one.trans hm.one
  have hc' := zero_le_one.trans hc
  have hf := (Cap.gradient_smooth (Cap.gradient_smooth
    (SelectedCartesian.normal_smooth r w))).continuous.norm
  have hg := (Cap.gradient_smooth (AuxiliaryMetric.symbols_smooth D)).continuous.norm
  have h₁ := eLpNorm_add_le (μ := outer) hf.aestronglyMeasurable hg.aestronglyMeasurable
    (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [eLpNorm_norm,eLpNorm_norm] at h₁
  have h₂ := eLpNorm_add_le (μ := outer) (hf.add hg).aestronglyMeasurable
    ((mass_continuous r w).pow 2).aestronglyMeasurable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  refine h₂.trans ((add_le_add (h₁.trans (add_le_add hn.gradient
    ((eLpNorm_mono_measure _ outer_le).trans (symbol_pair hm).2)))
      (mass_squared r w hm hc hn hp)).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul,← add_mul]

theorem exterior_first {q : ℝ≥0∞} (hq : q = 2 ∨ q = 4) :
    eLpNorm F q ((dV D.g).restrict coreᶜ) ≤ ENNReal.ofReal (exteriorCost Cm C * ε) := by
  refine le_trans (geometric hm hq (A := 648 * (C + Cm)) ?_)
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left ..) ENNReal.toReal_nonneg))
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 648)]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := mass r w) ?_ q).trans
    (mul_le_mul_right (mass_bound r w hm hc hn hp hq) _)
  filter_upwards with x
  rw [Real.norm_of_nonneg (show 0 ≤ F x from Real.sqrt_nonneg _),
    Real.norm_of_nonneg (mass_nonneg r w x)]
  exact first_bound r w x

theorem exterior_second :
    eLpNorm Z 2 ((dV D.g).restrict coreᶜ) ≤ ENNReal.ofReal (exteriorCost Cm C * ε) := by
  refine le_trans (geometric hm (.inl rfl) (A := 648000 * (C + Cm + (C + Cm)^2)) ?_)
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right ..) ENNReal.toReal_nonneg))
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 648000)]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := majorant r w) ?_ 2).trans
    (mul_le_mul_right (majorant_bound r w hm hc hn hp) _)
  filter_upwards with x
  rw [Real.norm_of_nonneg (show 0 ≤ Z x from Real.sqrt_nonneg _)]
  exact (second_bound r w x).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

end Curvature.Initial.SelectedNormal
