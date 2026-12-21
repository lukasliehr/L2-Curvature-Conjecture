import Curvature.Initial.Annulus.Auxiliary.Basic
import Curvature.Initial.Annulus.InputBounds
import Curvature.Parabolic.Continuation.Setting

/-!
# Quantitative conclusions for the same auxiliary fields

Lemma 46.3, `st:initial-defects:aux`. The two low constants are
independent of the higher annulus bounds, and the same cutoff input
is used for every assertion. Its threshold already implies ε ≤ 1.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary
open Parabolic
open Parabolic.Graph (Field Ambient)
open Extension.Classical (Choices Setup metricTrace)
open Continuity (geometricNorm)

structure Result (CD CH ε : ℝ) (L : ℕ → ℝ) (h l g k : Field) : Prop where
  data : Graph.Data 1 g k
  elliptic : Continuation.Data 1 (1/2) 2 g k
  exterior_closed : ∀ x : Ambient, 1 ≤ ‖x‖ → g x = 1 ∧ k x = 0
  core : ∀ x : Ambient, ‖x‖ ≤ 3/4 → g x = h x ∧ k x = l x
  trace_zero : ∀ x, metricTrace g k x = 0
  vanish : ∀ x : Ambient, ‖x‖ ≤ 3/4 ∨ 1 ≤ ‖x‖ → E g k x = 0 ∧ J g k x = 0
  defect : defectNorm g k ≤ ENNReal.ofReal (CD*ε)
  pointwise : ∀ x, defectLength g k x ≤ CD*ε
  cartesian : cartesianNorm g k ≤ ENNReal.ofReal (CH*ε)
  geometric : geometricNorm g k ≤ ENNReal.ofReal (CH*ε)
  annular : ∀ m, annularNorm g k m ≤ ENNReal.ofReal (L m * ε)

theorem Result.support {CD CH ε : ℝ} {L : ℕ → ℝ} {h l g k : Field}
    (H : Result CD CH ε L h l g k) :
    Function.support (E g k) ∪ Function.support (J g k) ⊆ shell := by
  intro x hx
  by_contra hn
  have hh : ‖x‖ ≤ 3/4 ∨ 1 ≤ ‖x‖ := by
    by_cases h : ‖x‖ ≤ 3/4
    · exact Or.inl h
    · exact Or.inr (le_of_not_ge fun hu => hn ⟨(not_le.mp h).le,hu⟩)
  exact hx.elim (fun h => h (H.vanish x hh).1) (fun h => h (H.vanish x hh).2)

variable {c : Choices} {S : Setup c} {p : Parameters S}

theorem size_one (D : CutoffInput p) : D.d.η.toReal ≤ 1 := D.small_real.trans p.eta_range.2.2

theorem elliptic (D : CutoffInput p) : Continuation.Data 1 (1/2) 2 D.g D.k := by
  refine ⟨D.graph_data,by norm_num,by norm_num,fun x v => ⟨(D.comparison x v).1,?_⟩⟩
  exact (D.comparison x v).2.trans
    (mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ)/2 ≤ 2) (sq_nonneg _))

end Curvature.Initial.Annulus.Auxiliary
