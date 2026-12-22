import Curvature.Initial.ForcedStrip.SecondLapse

/-!
# Absorbing the second angular estimates

Theorem 49.27 (`st:initial-angular:second-theorem`). Retain the
pointwise error through absorption. Finiteness of the three
closure norms is used only when passing to real numbers, and no
division by the size of the data occurs.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.ForcedStrip.Second
open Angular (Sphere)
open Parabolic.Graph (Field)
open Phase (coordinate)
open Norms (mixedComponents)

variable {CL ε : ℝ} {τ : Types} {g k : Field} {F : Phase} {w : Sphere}
  (d : Direction w)

def total (F : Phase) (w : Sphere) (g : Field) (d : Direction w) :=
  F.A₂ w g d + F.secondThetaSize w g d + F.Z₂ w g d

theorem finite (H : Datum τ CL ε g k F) (d : Direction w) :
    total F w g d < ⊤ := by
  obtain ⟨_,_,_,ha,ht,hy⟩ := H.closure_finite d
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ha,ht⟩,hy⟩

theorem normal_le (F : Phase) (w : Sphere) (g : Field) (d : Direction w) :
    mixedComponents F w 2 (1/2) (coordinate (F.vectorN g w (F.Z w g d))) ≤ F.Z₂ w g d :=
  le_add_self.trans (le_self_add.trans le_self_add)

theorem data {A T Y n Z t e b : ℝ≥0∞}
    (he : e ≤ 1) (hn : n ≤ Y) (hz : Z ≤ b * (1+Y)) (ht : t ≤ b * (Y+e)) :
    1 + A + n + Z + t ≤ (1+2*b) * (1+(A+T+Y)) := by
  have hY : 1 + Y ≤ 1 + (A+T+Y) := add_le_add le_rfl le_add_self
  have h₀ : 1 + A + n ≤ 1 + (A+T+Y) := by
    rw [add_assoc]
    exact add_le_add le_rfl (add_le_add le_self_add hn)
  have h₁ := hz.trans (mul_le_mul_right hY _)
  have h₂ : Y + e ≤ 1 + (A+T+Y) := by
    rw [add_comm]
    exact (add_le_add he le_rfl).trans hY
  exact (add_le_add (add_le_add h₀ h₁) (ht.trans (mul_le_mul_right h₂ _))).trans_eq
    (by ring)

def factor (c : ℝ) := c * (c+2)

theorem combine {A T Y E c e : ℝ≥0∞}
    (ha : A ≤ c*e*(1+(A+T+Y))) (ht : T+Y+E ≤ c * (A + e*(1+Y))) :
    A+T+Y+E ≤ c*(c+2)*e*(1+(A+T+Y)) := by
  have hy : 1 + Y ≤ 1 + (A+T+Y) := add_le_add le_rfl le_add_self
  have hh := ht.trans (mul_le_mul_right (add_le_add ha (mul_le_mul_right hy _)) c)
  exact le_trans (le_of_eq (by ac_rfl)) ((add_le_add ha hh).trans_eq (by ring))

theorem absorb {R : ℝ≥0∞} {c : ℝ} (hf : R < ⊤) (hc : 0 < c)
    (hs : ε ≤ (2*c)⁻¹)
    (hr : R ≤ ENNReal.ofReal c * ENNReal.ofReal ε * (1+R)) :
    1 + R ≤ 2 := by
  have hh : R ≤ ENNReal.ofReal (1/2) * (1+R) := by
    rw [← one_div,le_div_iff₀ (by positivity)] at hs
    refine hr.trans (mul_le_mul_left ?_ _)
    rw [← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have he := ENNReal.toReal_mono (by finiteness) hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_add ENNReal.one_ne_top hf.ne,ENNReal.toReal_one] at he
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by norm_num),
    ENNReal.toReal_add ENNReal.one_ne_top hf.ne,ENNReal.toReal_one,ENNReal.toReal_ofNat]
  linarith

end Curvature.Initial.ForcedStrip.Second
