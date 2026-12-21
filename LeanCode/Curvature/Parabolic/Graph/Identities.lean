import Curvature.Parabolic.Graph.Identities.Phase
import Curvature.Parabolic.Graph.Identities.Shape
import Curvature.Sobolev.ThreeSmooth

/-!
# Lapse, normal and the phase equation

Lemma 20.16(b,c) (`st:parabolic:graph-identities`). The metric
gradient uses the inverse metric on the Cartesian differential.
All fields on a level are transported by the actual inverse labels.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Graph
open Sobolev (Domain axis classicalGradient)
open RicciCoordinates (form grad)

def metricGradient (g : Field) (u : Ambient → ℝ) (x : Ambient) : Ambient :=
  euclideanOperator (g x)⁻¹ (classicalGradient u x)

def gradientLength (g : Field) (u : Ambient → ℝ) (x : Ambient) : ℝ :=
  Real.sqrt (form (g x) (metricGradient g u x) (metricGradient g u x))

def curvatureDefect (g k : Field) (f : Label → ℝ) (w : Label) : ℝ :=
  mean g f w - form (k (Φ f w)) (normal g f w) (normal g f w)

def phaseEquation (g k : Field) (J : Set ℝ) (f : Label → ℝ) : Prop :=
  ∀ x ∈ image J f, curvatureDefect g k f (labels J f x) = 1 - lapse g J f (speed f) x

namespace Rising
variable {J : Set ℝ} {f : Label → ℝ} {w : Label} {g k : Field} {R : ℝ} (h : Rising J f)
include h

theorem vertical_pos (c : ℝ) (hw : w ∈ strip J) :
    0 < fderiv ℝ (phase c J f) (Φ f w) (axis (Fin.last 2)) := by
  rw [h.derivative_phase c hw,q_vertical,mul_one]
  exact inv_pos.mpr (h.positive _ hw)

theorem phase_regular (c : ℝ) {x : Ambient} (hx : x ∈ image J f) :
    fderiv ℝ (phase c J f) x ≠ 0 := by
  obtain ⟨w,hw,rfl⟩ := hx
  intro he
  have hp := h.vertical_pos c hw
  rw [he,zero_apply] at hp
  exact lt_irrefl _ hp

theorem phase_components (c : ℝ) (hw : w ∈ strip J) :
    classicalGradient (phase c J f) (Φ f w) = (speed f w)⁻¹ • q (slope f w) := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (phase c J f) (Φ f w) (axis i) = _
  rw [h.derivative_phase c hw]
  simp [axis,EuclideanSpace.inner_single_right]

theorem lapse_value (g : Field) (hw : w ∈ strip J) :
    lapse g J f (speed f) (Φ f w) = speed f w / weight g f w :=
  h.time.lapse_apply h.positive g hw

theorem gradient (c : ℝ) (hg : ∀ x, (g x).PosDef) (hw : w ∈ strip J) :
    metricGradient g (phase c J f) (Φ f w) =
      (lapse g J f (speed f) (Φ f w))⁻¹ • normal g f w := by
  have hW := (W_pos (hg (Φ f w)) (slope f w)).ne'
  rw [metricGradient,h.phase_components c hw,map_smul,h.lapse_value g hw,weight,
    normal,N,smul_smul,inv_div,div_eq_mul_inv]
  rw [mul_right_comm, mul_inv_cancel₀ hW,one_mul]

theorem normal_phase (c : ℝ) (hg : ∀ x, (g x).PosDef) (hw : w ∈ strip J) :
    lapse g J f (speed f) (Φ f w) • metricGradient g (phase c J f) (Φ f w) =
      normal g f w := by
  have hp := h.time.lapse_pos h.positive hg (show Φ f w ∈ image J f from ⟨w,hw,rfl⟩)
  rw [h.gradient c hg hw,smul_inv_smul₀ hp.ne']

theorem musical (c : ℝ) (hg : ∀ x, (g x).PosDef) (hw : w ∈ strip J) (v : Ambient) :
    form (g (Φ f w)) (metricGradient g (phase c J f) (Φ f w)) v =
      fderiv ℝ (phase c J f) (Φ f w) v := by
  have hW := (W_pos (hg (Φ f w)) (slope f w)).ne'
  rw [h.gradient c hg hw,map_smul,smul_apply,smul_eq_mul,h.lapse_value g hw,normal,
    form_N (hg _),h.derivative_phase c hw,weight,inv_div,div_eq_mul_inv]
  field_simp

theorem lapse_length (c : ℝ) (hg : ∀ x, (g x).PosDef) (hw : w ∈ strip J) :
    lapse g J f (speed f) (Φ f w) = (gradientLength g (phase c J f) (Φ f w))⁻¹ := by
  have hp := h.time.lapse_pos h.positive hg (show Φ f w ∈ image J f from ⟨w,hw,rfl⟩)
  rw [gradientLength,h.gradient c hg hw,map_smul,map_smul,smul_apply,
    smul_eq_mul,smul_eq_mul,normal,form_N_self (hg _),mul_one,← sq,
    Real.sqrt_sq (inv_pos.mpr hp).le,inv_inv]

theorem identity (hD : Data R g k) (hw : w ∈ strip J) :
    weight g f w * (curvatureDefect g k f w - 1 + lapse g J f (speed f) (Φ f w)) =
      speed f w - rhs g k f w := by
  have hW := (W_pos (hD.positive (Φ f w)) (slope f w)).ne'
  rw [curvatureDefect,h.spatial.mean_eq hD hw,h.lapse_value g hw,rhs,source,B]
  unfold weight metric normal
  field_simp
  ring

theorem pointwise (hD : Data R g k) (hw : w ∈ strip J) :
    speed f w = rhs g k f w ↔
      curvatureDefect g k f w = 1 - lapse g J f (speed f) (Φ f w) := by
  have hp : weight g f w ≠ 0 := (W_pos (hD.positive _) _).ne'
  rw [← sub_eq_zero,← h.identity hD hw,mul_eq_zero,or_iff_right hp]
  constructor <;> intro he <;> linarith

theorem equivalent (hD : Data R g k) :
    equation g k J f (speed f) ↔ phaseEquation g k J f := by
  constructor
  · rintro he _ ⟨w,hw,rfl⟩
    rw [h.time.labels_left h.positive hw]
    exact (h.pointwise hD hw).mp (he hw)
  · intro he w hw
    have hh := he (Φ f w) ⟨w,hw,rfl⟩
    rw [h.time.labels_left h.positive hw] at hh
    exact (h.pointwise hD hw).mpr hh

end Rising
end Curvature.Parabolic.Graph
