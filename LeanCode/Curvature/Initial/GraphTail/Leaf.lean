import Curvature.Initial.Continuity.Bootstrap
import Curvature.Parabolic.Continuation.Weight
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Leaf norms on the plane with an integrable majorant

Lemma `st:fd067-1:graph-tail-norms`. A single fourth-power
majorant works at every finite exponent at least one. Its integral
gives the same numerical constant for the leaf and volume bounds.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal Real
noncomputable section

namespace Curvature.Initial.GraphTail
open Parabolic.Graph (Plane Label Field slice_continuous)
open Parabolic.Continuation.Weight (power)
open Continuity (times box rho area leafSup)

def tail := power (-4)

theorem tail_pos (y : Plane) : 0 < tail y :=
  Parabolic.Continuation.Weight.power_pos _ _

theorem tail_le (y : Plane) : tail y ≤ 1 := by
  unfold tail power
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (Parabolic.Continuation.Weight.one_le _) (by norm_num)

theorem tail_integrable : Integrable tail volume := by
  rw [tail,Parabolic.Continuation.Weight.power_eq]
  exact integrable_rpow_neg_one_add_norm_sq (by rw [finrank_euclideanSpace_fin]; norm_num)

def C (p : ℝ) : ℝ := (20 * ∫ y, tail y) ^ p⁻¹

theorem int_nonneg : 0 ≤ ∫ y, tail y :=
  integral_nonneg fun y => (tail_pos y).le

theorem C_nonneg (p : ℝ) : 0 ≤ C p :=
  Real.rpow_nonneg (mul_nonneg (by norm_num) int_nonneg) _

variable {b p A : ℝ} {g : Field} {f u : Label → ℝ} {s : ℝ}

theorem cost_power (hp : 1 ≤ p) (hA : 0 ≤ A) :
    ENNReal.ofReal (C p * A) ^ p = ENNReal.ofReal (20 * A^p * ∫ y, tail y) := by
  have hp' := zero_lt_one.trans_le hp
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (C_nonneg _) hA) hp'.le,
    Real.mul_rpow (C_nonneg _) hA,C,
    Real.rpow_inv_rpow (mul_nonneg (by norm_num) int_nonneg) hp'.ne']
  congr 1
  ring

def trace (g : Field) (f u : Label → ℝ) (p s : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun y => u (s,y)) (ENNReal.ofReal p) (area g f s)

def mixed (b : ℝ) (g : Field) (f u : Label → ℝ) (p : ℝ) : ℝ≥0∞ :=
  eLpNorm (trace g f u p) (ENNReal.ofReal p) (volume.restrict (times b))

def mass (g : Field) (f u : Label → ℝ) (p : ℝ) (w : Label) : ℝ :=
  rho g f w * ‖u w‖^p

theorem norm_power {E V : Type*} [MeasurableSpace E] [ENorm V] (v : E → V)
    (μ : Measure E) (hp : 1 ≤ p) :
    eLpNorm v (ENNReal.ofReal p) μ ^ p = ∫⁻ y, ‖v y‖ₑ ^ p ∂μ := by
  have h := zero_lt_one.trans_le hp
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr h).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal h.le,lintegral_rpow_enorm_eq_rpow_eLpNorm' h]

theorem mass_nn (g : Field) (f u : Label → ℝ) (p : ℝ) (w : Label) :
    0 ≤ mass g f u p w :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

theorem mass_eq (g : Field) (f u : Label → ℝ) (hp : 1 ≤ p) (w : Label) :
    ENNReal.ofReal (mass g f u p w) = ENNReal.ofReal (rho g f w) * ‖u w‖ₑ ^ p := by
  rw [mass,ENNReal.ofReal_mul (show 0 ≤ rho g f w from Real.sqrt_nonneg _),
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (zero_le_one.trans hp),ofReal_norm]

structure Decay (b : ℝ) (u : Label → ℝ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  cont : ContinuousOn u (box b)
  bound : ∀ w ∈ box b, |u w| ≤ A * tail w.2

variable (h : Decay b u A) (hr : ContinuousOn (rho g f) (box b))
    (hr' : ∀ w ∈ box b, rho g f w ≤ 4) (hp : 1 ≤ p)

namespace Decay

include h hr hp in
theorem mass_continuous : ContinuousOn (mass g f u p) (box b) :=
  hr.mul ((Real.continuous_rpow_const (q := p) (zero_le_one.trans hp)).comp_continuousOn h.cont.norm)

include h hr' hp in
theorem mass_le (w : Label) (hw : w ∈ box b) :
    mass g f u p w ≤ 4 * A^p * tail w.2 := by
  have hA := h.nonneg
  have h₁ := tail_pos w.2
  have hn : ‖u w‖ ≤ A * tail w.2 := by rw [Real.norm_eq_abs]; exact h.bound w hw
  refine (mul_le_mul (hr' w hw)
    (Real.rpow_le_rpow (norm_nonneg _) hn (zero_le_one.trans hp))
    (Real.rpow_nonneg (norm_nonneg _) _) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [Real.mul_rpow hA h₁.le,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one h₁.le (tail_le _) hp)
    (by positivity)

include h hr hp in
theorem trace_power (hs : s ∈ times b) :
    trace g f u p s ^ p = ∫⁻ y, ENNReal.ofReal (mass g f u p (s,y)) := by
  have hm := (slice_continuous hr hs).measurable.ennreal_ofReal
  have hv := (slice_continuous h.cont hs).measurable.enorm.pow_const p
  rw [trace,norm_power _ _ hp,area,lintegral_withDensity_eq_lintegral_mul _ hm hv]
  exact lintegral_congr fun y => (mass_eq g f u hp (s,y)).symm

include h hr hr' hp

theorem mass_integrable (hs : s ∈ times b) :
    Integrable (fun y => mass g f u p (s,y)) volume := by
  have hc := (slice_continuous (h.mass_continuous hr hp) hs).aestronglyMeasurable (μ := volume)
  refine (tail_integrable.const_mul (4*A^p)).mono' hc (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mass_nn _ _ _ _ _)]
  exact h.mass_le hr' hp _ ⟨hs,trivial⟩

theorem leaf_power (hs : s ∈ times b) :
    trace g f u p s ^ p = ENNReal.ofReal (∫ y, mass g f u p (s,y)) := by
  rw [h.trace_power hr hp hs]
  exact (ofReal_integral_eq_lintegral_ofReal (h.mass_integrable hr hr' hp hs)
    (.of_forall fun y => mass_nn _ _ _ _ _)).symm

theorem leaf_bound (hs : s ∈ times b) :
    trace g f u p s ^ p ≤ ENNReal.ofReal (4 * A^p * ∫ y, tail y) := by
  rw [h.leaf_power hr hr' hp hs,← integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (integral_mono (h.mass_integrable hr hr' hp hs)
    (tail_integrable.const_mul _) (fun y => h.mass_le hr' hp _ ⟨hs,trivial⟩))

theorem leaf_sup_bound : leafSup b g f (ENNReal.ofReal p) u ≤ ENNReal.ofReal (C p * A) := by
  have hA := h.nonneg
  refine iSup₂_le fun s hs => (ENNReal.rpow_le_rpow_iff (zero_lt_one.trans_le hp)).mp ?_
  rw [cost_power hp hA]
  refine (h.leaf_bound hr hr' hp hs).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hA _)) int_nonneg

theorem trace_continuous : ContinuousOn (trace g f u p) (times b) := by
  have hc := h.mass_continuous hr hp
  have hi : ContinuousOn (fun s => ∫ y, mass g f u p (s,y)) (times b) := by
    refine continuousOn_of_dominated (F := fun s y => mass g f u p (s,y))
      (fun s hs => (slice_continuous hc hs).aestronglyMeasurable) ?_
      (tail_integrable.const_mul (4*A^p)) (.of_forall fun y => ?_)
    · intro s hs
      refine .of_forall fun y => ?_
      rw [Real.norm_of_nonneg (mass_nn _ _ _ _ _)]
      exact h.mass_le hr' hp _ ⟨hs,trivial⟩
    · exact hc.comp (continuousOn_id.prodMk continuousOn_const) fun _ hs => ⟨hs,trivial⟩
  refine (ENNReal.continuous_rpow_const (y := p⁻¹) |>.comp_continuousOn
    (ENNReal.continuous_ofReal.comp_continuousOn hi)).congr ?_
  intro s hs
  simp only [Function.comp_apply,← h.leaf_power hr hr' hp hs,← ENNReal.rpow_mul,
    mul_inv_cancel₀ (zero_lt_one.trans_le hp).ne',ENNReal.rpow_one]

end Decay
end Curvature.Initial.GraphTail
