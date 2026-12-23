import Curvature.Coulomb.TimeRecord.Regularity
import Curvature.LowReference.Potential

/-!
# Hypotheses of the temporal record

For `st:fd198-1:time-record`. The hypotheses are read in the Cartesian labels of a framed product.
The metric, the frame and the spatial connection are smooth paths at every spatial order. For the
inverse metric, the lapse and its reciprocal only one time derivative of the values is assumed, for
`a_i = e_i(log n)` one time derivative in `H²`, and for the lowered entries of `A₀` the values and
one time derivative. The fields of all orders have the classes of the window calculus.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Matrix Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Coulomb.TimeRecord

open Bel (ChartPoint ChartSmooth)
open Coulomb.Window (BoundedPath LpPath SobolevPath)
open Harmonic (X)
open LowReference (ClassB ClassH arrayField smooth_frame smooth_gradient smooth_iff smooth_metric
  spaceGradient timeDerivative window)
open Optical.Lapse (Framed slab)
open Sobolev (axis classicalGradient)
open Strategy (Pair)
open Strategy.NormalGraph (metricArray)

/-- The entries `a_i = e_i(log n)` in the labels. -/
def logSlope {a : ℝ} (B : Framed a) (i : Fin 3) (z : ChartPoint) : ℝ :=
  fderivWithin ℝ (fun y => Real.log (B.n y)) (slab a) z (B.e i.succ z)

/-- The hypotheses of `st:fd198-1:time-record` on `[0,a] × ℝ³`, with all norms for `dx`. The frame
is `e_i = E_i^p ∂_p`, and `A_i`, `A₀` are given by their independent lowered entries. The order `⊤`
in time stands for all finite orders. For `g⁻¹`, `n`, `n⁻¹` and `(a_i)` there is one time
derivative, for `A₀` the paths of the values and of the classical time derivative. -/
structure TimeInput {a : ℝ} (B : Framed a) (Λ ν : ℝ) : Prop where
  one_le : 1 ≤ Λ
  pos : 0 < ν
  comparison : ∀ z ∈ slab a, ∀ v : X, Λ⁻¹ * ‖v‖ ^ 2 ≤ B.g z v v ∧ B.g z v v ≤ Λ * ‖v‖ ^ 2
  lapse : ∀ z ∈ slab a, B.n z ∈ Icc ν 1
  tail : ∀ t ∈ Icc 0 a, Tendsto (fun R : ℝ => eLpNorm (fun x : X => metricArray B t x - 1) ⊤
    (volume.restrict {x : X | R < ‖x‖})) atTop (𝓝 0)
  metric : ∀ m, BoundedPath 0 a ⊤ m (metricArray B)
  metric_gradient : ∀ m, SobolevPath 0 a ⊤ m fun t => classicalGradient (metricArray B t)
  frame : ∀ m, BoundedPath 0 a ⊤ m (LowReference.frameArray B)
  frame_gradient : ∀ m, SobolevPath 0 a ⊤ m fun t => classicalGradient (LowReference.frameArray B t)
  connection : ∀ m, SobolevPath 0 a ⊤ m fun t x => arrayField B.pairs (t,x)
  inverse : BoundedPath 0 a 1 0 fun t x => (metricArray B t x)⁻¹
  lapse_path : BoundedPath 0 a 1 0 fun t x => B.n (t,x)
  reciprocal : BoundedPath 0 a 1 0 fun t x => (B.n (t,x))⁻¹
  slope : SobolevPath 0 a 1 2 fun t x => arrayField (logSlope B) (t,x)
  temporal : LpPath (Icc 0 a) 6 volume fun t (x : X) => arrayField B.pairs₀ (t,x)
  temporal_time : LpPath (Icc 0 a) 6 volume fun t (x : X) =>
    timeDerivative 0 a (arrayField B.pairs₀) (t,x)
  temporal_gradient : SobolevPath 0 a 0 2 fun t x => spaceGradient (arrayField B.pairs₀) (t,x)
  temporal_gradient_time : SobolevPath 0 a 0 2 fun t x =>
    spaceGradient (timeDerivative 0 a (arrayField B.pairs₀)) (t,x)

/-- An array of smooth entries on the closed slab is smooth. -/
theorem array_smooth {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a) {U : ι → ChartPoint → ℝ}
    (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab a)) : ChartSmooth (window 0 a) (arrayField U) :=
  (smooth_iff ha).mpr (contDiffOn_euclidean.mpr hU)

namespace TimeInput

variable {a Λ ν : ℝ} {B : Framed a} (h : TimeInput B Λ ν)
include h

theorem metric_class : ClassB 0 a fun z => metricArray B z.1 z.2 where
  bounded := ⟨smooth_metric B, h.metric⟩
  gradient := ⟨smooth_gradient B.length (smooth_metric B), h.metric_gradient⟩

theorem frame_class : ClassB 0 a fun z => LowReference.frameArray B z.1 z.2 where
  bounded := ⟨smooth_frame B, h.frame⟩
  gradient := ⟨smooth_gradient B.length (smooth_frame B), h.frame_gradient⟩

theorem metric_entry (p q : Fin 3) : ClassB 0 a fun z => metricArray B z.1 z.2 p q :=
  h.metric_class.linear (LowReference.JetData.matrixEntry p q)

theorem frame_entry (p i : Fin 3) : ClassB 0 a fun z => (B.e i.succ z).2 p :=
  h.frame_class.linear (LowReference.JetData.matrixEntry p i)

theorem column_class (j : Fin 3) : ClassB 0 a fun z => (B.e j.succ z).2 :=
  h.frame_class.linear (LinearMap.toContinuousLinearMap (Coulomb.column j))

theorem pair_class (p : Fin 3 × Pair) : ClassH 0 a (B.pairs p) :=
  ClassH.array_iff.mp ⟨array_smooth B.length B.pairs_smooth, h.connection⟩ p

/-- All lowered entries of the spatial connection are smooth paths in every `H^m`. -/
theorem conn_class (l : Fin 3) (α β : Fin 4) : ClassH 0 a (B.conn l.succ α β) := by
  rcases lt_trichotomy α β with hl | rfl | hl
  · exact h.pair_class (l,⟨(α,β),hl⟩)
  · exact ClassH.zero.congr fun z hz => B.conn_diag hz _ _
  · exact (h.pair_class (l,⟨(β,α),hl⟩)).neg.congr fun z hz => B.conn_skew hz _ _ _

end TimeInput

end Curvature.Coulomb.TimeRecord
