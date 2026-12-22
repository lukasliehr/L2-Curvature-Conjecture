import Curvature.Initial.SelectedCartesian.Partial
import Curvature.Initial.SelectedCartesian.Second

/-!
# Integrating the normal derivative estimates

Take the fourth and second norms in Cartesian volume after the
ellipticity comparison. The only quadratic term is the square of a
sum of two fourth-norm factors.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedCartesian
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

def base (Cm C : ℝ) := 2 * C + Cm
def firstCost (Cm C : ℝ) := 54 * base Cm C
def secondCost (Cm C : ℝ) := 2916 * (base Cm C + (base Cm C)^2)
def cost (Cm C : ℝ) := 4 * (8*C + (firstCost Cm C + secondCost Cm C))

theorem budgets {Cm C : ℝ} (hm : 1 ≤ Cm) (hc : 1 ≤ C) :
    1 ≤ cost Cm C ∧ firstCost Cm C ≤ cost Cm C ∧ secondCost Cm C ≤ cost Cm C ∧
    firstCost Cm C + secondCost Cm C ≤ cost Cm C := by
  have hp := zero_le_one.trans hm
  have hs := zero_le_one.trans hc
  have h₁ : 0 ≤ firstCost Cm C := by unfold firstCost base; positivity
  have h₂ : 0 ≤ secondCost Cm C := by unfold secondCost base; positivity
  unfold cost
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

variable {c : Choices} {S : Setup c} {p : Parameters S} {C Cm : ℝ} {D : CutoffInput p}
    {u : Inversion.Seed}
local notation "ε" => D.d.η.toReal
variable (r : Bounds.Regular D.g u) (w : Sphere)
local notation "M" => r.cartesian
local notation "V" => r.N w
local notation "Y" => r.cartesian.nabla V
local notation "F" => firstLength M V
local notation "Z" => secondLength M V
local notation "L" => Low.symbolLength D.g
local notation "T" => Low.symbols D.g

theorem symbol_pair (hm : AuxiliaryMetric.Result D Cm) :
    eLpNorm T 2 volume ≤ ENNReal.ofReal (Cm * ε) ∧
    eLpNorm (classicalGradient T) 2 volume ≤ ENNReal.ofReal (Cm * ε) := by
  have hs := (AuxiliaryMetric.symbols_smooth D).of_le (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω))
  have hk := AuxiliaryMetric.symbols_compact D
  obtain ⟨hl,hu⟩ := h1_lower hs (hs.continuous.memLp_of_hasCompactSupport hk)
    (Sobolev.classicalGradient_memLp hs hk 2)
  exact ⟨hl.trans hm.h1,hu.trans hm.h1⟩

theorem to_cartesian (hm : AuxiliaryMetric.Result D Cm) {q : ℝ≥0∞}
    (hq : q = 2 ∨ q = 4) (f : Ambient → ℝ)
    (hh : eLpNorm f q (dV D.g) ≤ ENNReal.ofReal (C * ε)) :
    eLpNorm f q volume ≤ ENNReal.ofReal (2 * C * ε) := by
  refine (AuxiliaryMetric.compare hm.auxiliary hm.elliptic.2 f q).1.trans ?_
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hh
  conv_rhs => rw [← Real.rpow_one 2]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rcases hq with rfl|rfl <;> norm_num)

theorem majorant_continuous : Continuous (F + L) :=
  (first_continuous r w).add (AuxiliaryMetric.symbols_smooth D).continuous.norm

theorem majorant (hm : AuxiliaryMetric.Result D Cm) (hc : 1 ≤ C) {q : ℝ≥0∞}
    (hq : q = 2 ∨ q = 4) (hh : eLpNorm F q (dV D.g) ≤ ENNReal.ofReal (C * ε)) :
    eLpNorm (F + L) q volume ≤ ENNReal.ofReal (base Cm C * ε) := by
  have ht : eLpNorm L q volume ≤ ENNReal.ofReal (Cm * ε) := by
    change eLpNorm (fun x => ‖T x‖) q volume ≤ _
    rw [eLpNorm_norm]
    rcases hq with rfl|rfl
    · exact (symbol_pair hm).1
    exact hm.four
  have hp := zero_le_one.trans hm.one
  have hs := zero_le_one.trans hc
  have hu : 0 ≤ ε := ENNReal.toReal_nonneg
  rw [base,add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (eLpNorm_add_le (first_continuous r w).aestronglyMeasurable
    (AuxiliaryMetric.symbols_smooth D).continuous.norm.aestronglyMeasurable
    (by rcases hq with rfl|rfl <;> norm_num)).trans (add_le_add (to_cartesian hm hq F hh) ht)

theorem gradient (hm : AuxiliaryMetric.Result D Cm) (hc : 1 ≤ C) {q : ℝ≥0∞}
    (hq : q = 2 ∨ q = 4) (hh : eLpNorm F q (dV D.g) ≤ ENNReal.ofReal (C * ε)) :
    eLpNorm (classicalGradient V) q volume ≤ ENNReal.ofReal (firstCost Cm C * ε) := by
  rw [firstCost,mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 54)]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := F + L) ?_ q).trans
    (mul_le_mul_right (majorant r w hm hc hq hh) _)
  filter_upwards with x
  exact (partial_bound r w x).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

theorem squared (hm : AuxiliaryMetric.Result D Cm) (he : ε ≤ 1) (hc : 1 ≤ C)
    (hh : eLpNorm F 4 (dV D.g) ≤ ENNReal.ofReal (C * ε)) :
    eLpNorm (fun x => ((F + L) x)^2) 2 volume ≤ ENNReal.ofReal ((base Cm C)^2 * ε) := by
  have hp := zero_le_one.trans hm.one
  have hs := zero_le_one.trans hc
  have hn : 0 ≤ base Cm C := by unfold base; positivity
  have hu : 0 ≤ ε := ENNReal.toReal_nonneg
  have h : eLpNorm (fun x => ((F + L) x)^2) 2 volume = eLpNorm (F + L) 4 volume ^ 2 := by
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs,ENNReal.rpow_two,ENNReal.ofReal_ofNat,
      show (2:ℝ≥0∞) * 2 = 4 by norm_num] using
      eLpNorm_norm_rpow (μ := volume) (p := 2) (F + L) (by norm_num : (0:ℝ) < 2)
  rw [h]
  refine (pow_le_pow_left₀ zero_le (majorant r w hm hc (.inr rfl) hh) 2).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity),mul_pow]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (by rw [sq]; exact mul_le_of_le_one_left hu he) (by positivity))

theorem gradient_two (hm : AuxiliaryMetric.Result D Cm) (he : ε ≤ 1) (hc : 1 ≤ C)
    (h₄ : eLpNorm F 4 (dV D.g) ≤ ENNReal.ofReal (C * ε))
    (hD : eLpNorm Z 2 (dV D.g) ≤ ENNReal.ofReal (C * ε)) :
    eLpNorm (classicalGradient (classicalGradient V)) 2 volume ≤
      ENNReal.ofReal (secondCost Cm C * ε) := by
  let G := fun x => ‖classicalGradient T x‖
  let B := fun x => ((F + L) x)^2
  have hs : Continuous G :=
    (Sobolev.classicalGradient_continuous ((AuxiliaryMetric.symbols_smooth D).of_le (by simp))).norm
  have hb : Continuous B := (majorant_continuous r w).pow 2
  have hg : eLpNorm G 2 volume ≤ ENNReal.ofReal (Cm * ε) := by
    rw [show G = fun x => ‖classicalGradient T x‖ from rfl,eLpNorm_norm]
    exact (symbol_pair hm).2
  rw [secondCost,mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2916)]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := Z + G + B) ?_ 2).trans
    (mul_le_mul_right ?_ _)
  · filter_upwards with x
    exact (twice_partial r w x).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have hz := second_continuous r w
  refine (eLpNorm_add_le (hz.add hs).aestronglyMeasurable hb.aestronglyMeasurable
    (by norm_num)).trans ((add_le_add ((eLpNorm_add_le hz.aestronglyMeasurable
      hs.aestronglyMeasurable (by norm_num)).trans (add_le_add
        (to_cartesian hm (.inl rfl) Z hD) hg)) (squared r w hm he hc h₄)).trans_eq ?_)
  have hp := zero_le_one.trans hm.one
  have hC := zero_le_one.trans hc
  have hu : 0 ≤ ε := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add
    (by positivity) (by positivity),← add_mul,← add_mul]
  rfl

end Curvature.Initial.SelectedCartesian
