import Curvature.Initial.RowFields.First
import Curvature.Initial.RowFields.Regular

/-!
# Norms used by the row decomposition

All estimates use the Cartesian spatial volume and the own phase's
area for traces. The frozen value is zero for a normal, so the entire
scaled normal is assigned to the increment.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowFields
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open StructuredSymbol (Pair)
open Rows (Side Kind Low High)
open Rows.Side Rows.Kind
open Sobolev (classicalGradient axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

def gain (P : Pair) := √P.caps.scale + P.caps.scale / P.d

structure Result (P : Pair) (C : ℝ) : Prop where
  one : 1 ≤ C
  first : ∀ s a, ∀ {w}, w ∈ (side P s).cap →
    FirstBound P w (low P s a w) (C * weight P a.kind)
  second : ∀ s a, ∀ {w}, w ∈ (side P s).cap →
    eLpNorm (high P s a w) 2 volume ≤ ENNReal.ofReal (C * weight P a.kind)
  change : ∀ a, isNormal a = false → ∀ {w}, w ∈ P.pair.left.cap →
    P.G.traceSup w (low P left a w - low P left a P.pair.left.center) ≤
      ENNReal.ofReal (C * weight P a.kind * gain P)
  tangent : ∀ i, ∀ {w}, w ∈ P.pair.left.cap →
    P.G.traceSup w (low P left (.tangent i) w - low P left (.tangent i) P.pair.left.center) ≤
      ENNReal.ofReal (C * P.E * √P.caps.scale)
  first_regular : ∀ s a, Regular P (low P s a)
  second_regular : ∀ s a, Regular P (high P s a)

variable {P : Pair} {C B A : ℝ} {w : Sphere} {f : Ambient → ℂ}

theorem FirstBound.enlarge (h : FirstBound P w f A) (ha : A ≤ B) :
    FirstBound P w f B :=
  ⟨h.fourth.trans (ENNReal.ofReal_le_ofReal ha),h.trace.trans (ENNReal.ofReal_le_ofReal ha)⟩

theorem FirstBound.smul (h : FirstBound P w f A) {b : ℝ} (hb : 0 ≤ b) :
    FirstBound P w (fun x => (b:ℂ) * f x) (b*A) := by
  have he {α : Type} [MeasurableSpace α] {μ : Measure α} {q : ℝ≥0∞}
      (v : α → Ambient) (hf : eLpNorm (fun y => f (v y)) q μ ≤ ENNReal.ofReal A) :
      eLpNorm (fun y => (b:ℂ) * f (v y)) q μ ≤ ENNReal.ofReal (b*A) := by
    change eLpNorm ((b:ℂ) • fun y => f (v y)) q μ ≤ _
    rw [eLpNorm_const_smul,← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg hb,
      ENNReal.ofReal_mul hb]
    exact mul_le_mul_right hf _
  exact ⟨he (q := 4) (μ := volume) id h.fourth,iSup_le fun s =>
    he (μ := P.G.area w s) (q := 2) (α := ↥(P.G.level w s)) Subtype.val
      ((le_iSup (fun t => eLpNorm (fun y : P.G.level w t => f y.val) 2 (P.G.area w t)) s).trans h.trace)⟩

namespace Result
variable (h : Result P C)
include h

theorem low (s : Side) (a : Low) (hw : w ∈ (side P s).cap) :
    FirstBound P w (RowFields.low P s a w) (C * weight P a.kind) :=
  h.first s a hw

theorem high (s : Side) (a : High) (hw : w ∈ (side P s).cap) :
    eLpNorm (RowFields.high P s a w) 2 volume ≤ ENNReal.ofReal (C * weight P a.kind) :=
  h.second s a hw

theorem frozen (a : Low) :
    eLpNorm (RowFields.frozen P a) 4 volume ≤ ENNReal.ofReal (C * weight P a.kind) := by
  unfold RowFields.frozen
  split
  · simp
  exact (h.first left a (mem_closedBall_self
    (mul_nonneg (zero_le_one.trans P.caps.radius) P.caps.scale_pos.le))).fourth

theorem symbol (i : Fin 3) (hw : w ∈ P.pair.left.cap) :
    P.G.traceSup w (RowFields.increment P (.tangent i) w) ≤
      ENNReal.ofReal (C * P.E * √P.caps.scale) := by
  rw [increment_eq _ _ rfl]
  exact h.tangent i hw

theorem increment (a : Low) (ha : isNormal a = false) (hw : w ∈ P.pair.left.cap) :
    P.G.traceSup w (RowFields.increment P a w) ≤ ENNReal.ofReal (C * weight P a.kind * gain P) := by
  rw [increment_eq _ _ ha]
  exact h.change a ha hw

theorem scaled (s : Side) (a : Low) (hw : w ∈ (side P s).cap) :
    FirstBound P w (RowFields.scaled P s a w) (2 * C * weight P a.kind) := by
  have h₀ : 0 ≤ factor P a := by unfold factor; split; exact P.d_pos.le; exact zero_le_one
  have h₂ : factor P a ≤ 2 := by unfold factor; split; exact P.d_le; norm_num
  refine ((h.first s a hw).smul h₀).enlarge ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans h.one)) (weight_nonneg P _)

theorem normal (k : Kind) (hw : w ∈ P.pair.left.cap) :
    P.G.traceSup w (RowFields.increment P (.normal k) w) ≤
      ENNReal.ofReal (C * weight P k * P.d) := by
  rw [increment_normal,mul_comm _ P.d]
  exact ((h.first left (.normal k) hw).smul P.d_pos.le).trace

end Result

end Curvature.Initial.RowFields
