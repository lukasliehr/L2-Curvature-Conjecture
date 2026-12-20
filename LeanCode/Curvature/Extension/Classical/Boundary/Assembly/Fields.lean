import Curvature.Extension.Classical.Agreement
import Curvature.Extension.Classical.Boundary.Assembly.Correction
import Curvature.Extension.Classical.Boundary.Orbit
import Curvature.Extension.Classical.Boundary.Weak

/-!
# Smooth fields of one selected orbit

For `st:classical-extension:smooth`, the smooth representatives and
all their differentiated classes are tied to the same selection.
The source is the linear expression because the selected constraint
vanishes on the whole space.
-/

open Filter MeasureTheory Metric Set Curvature.Extension.Selection
open Curvature.Hilbert.ImplicitBall (pair)
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.Extension.Classical.Boundary

open Residual Low Weighted
open scoped Curvature.Extension.Radial.RightInverse
attribute [local instance] inputSpace correctionReal pairReal sourceReal paramSpace
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 450000

def selectedCorrection (c : Choices) (d : Data) (s : Param → Correction) : Correction :=
  selected s (d.seedClass c)

def selectedInput (c : Choices) (d : Data) (s : Param → Correction) : Input :=
  pair (selectedCorrection c d s) (d.seedClass c)

def selectedMetric (c : Choices) (d : Data) (s : Param → Correction) : X → Sym :=
  d.joinedMetric c (selectedCorrection c d s)

def sourceField (v : X → CorrectionValue) : X → SourceValue :=
  localLinear (matrixField (Interior.first v)) (matrixField (Interior.second v))

def pathSum (c : Choices) (d : Data) (s : Param → Correction) (m : ℕ) :=
  ∑ α : JetIndex m, (‖pathPartial (correctionPath c d s) α‖ +
    ‖pathPartial (joinedPath c d s) α‖)

structure Fields (c : Choices) (d : Data) (s : Param → Correction) where
  v : X → CorrectionValue
  k : X → Sym
  v_smooth : ContDiff ℝ ∞ v
  g_smooth : ContDiff ℝ ∞ (selectedMetric c d s)
  k_smooth : ContDiff ℝ ∞ k
  f_smooth : ContDiff ℝ ∞ (sourceField v)
  v_rep : Interior.Represents (selectedCorrection c d s) v
  joined_rep : SmoothPair (J (selectedInput c d s)) (fun x => selectedMetric c d s x - eSym) k
  f_rep : RepresentsY (F (selectedInput c d s)) (sourceField v)
  v_partial : ∀ m : ℕ, ∀ α : JetIndex m, SmoothPair (pathPartial (correctionPath c d s) α).val
    (classicalPartial α.val (Interior.first v)) (classicalPartial α.val (Interior.second v))
  joined_partial : ∀ m : ℕ, ∀ α : JetIndex m, SmoothPair (pathPartial (joinedPath c d s) α)
    (classicalPartial α.val (fun x => selectedMetric c d s x - eSym)) (classicalPartial α.val k)
  in_ball : selectedInput c d s ∈ Metric.ball 0 τ
  exterior : Radial.ExteriorCorrection (selectedCorrection c d s)
  constraints : PhiRaw (selectedCorrection c d s) (d.seedClass c) =ᵐ[volume] 0
  equation : selectedCorrection c d s = Radial.Q c.transition 0 (F (selectedInput c d s))

namespace Fields

variable {c : Choices} {d : Data} {s : Param → Correction}

abbrev g (_ : Fields c d s) := selectedMetric c d s
abbrev f (w : Fields c d s) := sourceField w.v
abbrev z (_ : Fields c d s) := selectedCorrection c d s
abbrev y (_ : Fields c d s) := selectedInput c d s

theorem weak_data (w : Fields c d s) : WeakConstraintData w.z (d.seedClass c) :=
  Residual.weak_data w.in_ball

theorem elliptic (w : Fields c d s) : Elliptic w.g := by
  have he : w.g = metricField w.y.fst w.y.snd := rfl
  rw [he]
  exact Residual.elliptic w.in_ball

theorem k_ae (w : Fields c d s) : matrixField w.k =ᵐ[volume] d.joinedSecond c w.z :=
  (matrixField_congr w.joined_rep.lower_ae).trans (k_matrix w.in_ball)

theorem v_upper (w : Fields c d s) : ContDiff ℝ ∞ (Interior.first w.v) :=
  Interior.firstL.contDiff.comp w.v_smooth

theorem v_lower (w : Fields c d s) : ContDiff ℝ ∞ (Interior.second w.v) :=
  Interior.secondL.contDiff.comp w.v_smooth

theorem unique (w w' : Fields c d s) : w = w' := by
  have hv := correction_unique w.v_smooth w'.v_smooth w.v_rep w'.v_rep
  have hk := (w.joined_rep.unique w'.joined_rep).2
  cases w
  cases w'
  cases hv
  cases hk
  rfl

instance : Subsingleton (Fields c d s) := ⟨unique⟩

theorem source_unique (w : Fields c d s) {f : X → SourceValue}
    (hf : ContDiff ℝ ∞ f) (hr : RepresentsY (F w.y) f) : f = w.f := by
  refine Measure.eq_of_ae_eq (μ := volume) ?_ hf.continuous w.f_smooth.continuous
  filter_upwards [hr.1.symm.trans w.f_rep.1, hr.2.symm.trans w.f_rep.2] with x hx hy
  exact (WithLp.equiv 2 (ℝ × X)).injective (Prod.ext hx hy)

end Fields

end Curvature.Extension.Classical.Boundary
