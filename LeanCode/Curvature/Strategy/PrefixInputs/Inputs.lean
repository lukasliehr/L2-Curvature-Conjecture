import Curvature.Strategy.PrefixInputs.Bounds
import Curvature.Strategy.PrefixInputs.Second
import Curvature.Strategy.Provisional.Normal
import Curvature.Strategy.Selected.Exterior

/-!
# Prefix inputs and normal records of a selected datum

For `st:fd152-4:prefix-inputs`. A selected datum with `η ≤ 1`, exterior data on the same fields and
a `C¹` path of `1 - n` in the sum norm is an input record on `[0,S]` with the sizes `(m,η,β)` of the
datum. Every positive prefix has the restricted record, and for `d₀ ≥ d_*` the normal record at d₀.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Strategy.Selected.Datum

open scoped Sobolev.Homogeneous
open Provisional (Choices ExteriorData Inputs NormalRecord)
open Sobolev (ScalarEnergy)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
  {p : Initial.Annulus.Parameters A} {P : Choices p} {q : Numbers} (Y : Datum.{u} P q) {Λ r : ℝ}

/-- `1 - n` is a `C¹` path in the space E with the sum norm, with one-sided derivatives at the
caps. -/
def LapsePath : Prop := ∃ w : ℝ → ScalarEnergy, ContDiffOn ℝ 1 w (Icc 0 Y.S) ∧
  ∀ t ∈ Icc 0 Y.S, ScalarEnergy.value (w t) =ᵐ[volume] fun x => 1 - Y.framed.n (t,x)

/-- The inputs on the whole interval, with the sizes of the datum. -/
def inputs (hη : q.η ≤ 1) (E : ExteriorData P.toPreparation Y.input Y.threshold Λ
    Y.geometry.transported) (hw : Y.LapsePath) :
    Inputs P Y.input Y.threshold Y.S q.d (q.sizes hη) where
  toGeometry := Y.geometry
  input := Y.size_le_η
  initial := Y.initial
  bounds := Y.bounds
  half z hz := (E.lapse z.1 hz.1 z.2).1
  second_bounded := Y.geometry.second_bounded E
  derivatives := Y.derivatives
  lapse_path := by
    obtain ⟨w,hw,hv⟩ := hw
    exact homogeneous_path Y.framed hw hv
  curvature_path := Y.curvature_path

variable {hη : q.η ≤ 1} {E : ExteriorData P.toPreparation Y.input Y.threshold Λ
    Y.geometry.transported} {hw : Y.LapsePath}

/-- The fields of the inputs are those of the datum, and the sizes are `(m,η,β)`. -/
theorem inputs_geometry : (Y.inputs hη E hw).toGeometry = Y.geometry ∧
    (q.sizes hη).m = q.m ∧ (q.sizes hη).η = q.η ∧ (q.sizes hη).β = q.β := ⟨rfl,rfl,rfl,rfl⟩

/-- The normal record of the inputs at every distortion bound `d₀ ≥ d_*`. -/
theorem normalRecord {d₀ : ℝ} (hd : q.d ≤ d₀) : NormalRecord (Y.inputs hη E hw) d₀ :=
  (NormalRecord.of_bounds (I := Y.inputs hη E hw) (d₀ := q.d) Y.compared
    Y.gradient_three.2.2).mono hd

/-- The normal record on every prefix. -/
theorem normalRecord_prefix {d₀ : ℝ} (hd : q.d ≤ d₀) (hr : r ∈ Ioc 0 Y.S) :
    NormalRecord ((Y.inputs hη E hw).restrict hr) d₀ :=
  (Y.normalRecord hd).restrict hr

end Curvature.Strategy.Selected.Datum
