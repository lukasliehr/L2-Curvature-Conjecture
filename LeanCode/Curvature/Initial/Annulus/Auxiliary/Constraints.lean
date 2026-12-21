import Curvature.Initial.Annulus.Auxiliary.Locality
import Curvature.Initial.Local.Ambient

/-!
# Geometric interpretation of the auxiliary constraints

Lemma 46.3(1),(2), `st:initial-defects:aux`. The pullback includes
the extra scale in the second form. The momentum defect contracts
the derivative slot with the first tensor slot.
-/

open Filter MeasureTheory Set
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (field axis)
open Extension.Classical (Choices Setup)

variable {c : Choices} {S : Setup c} {p : Parameters S} (D : CutoffInput p)

theorem pullback {x : Ambient} (hx : ‖x‖ ≤ 3/4) :
    D.g x = ((4:ℝ)^2)⁻¹ • Dilation.pullback 4 D.g₀ x ∧
    D.k x = (4:ℝ)⁻¹ • Dilation.pullback 4 D.k₀ x := by
  obtain ⟨hg,hk⟩ := Physical.pullback D.w.g D.w.k
  rw [(D.inner hx).1,(D.inner hx).2,D.h_eq,D.l_eq,← hg,← hk]
  exact ⟨rfl,rfl⟩

theorem constraints (x : Ambient) :
    Chart.metricTrace (field D.g) (field D.k) x = 0 ∧
    (∀ j, (∑ i, ∑ l, (D.g x)⁻¹ i l * Chart.formD (field D.g) (field D.k)
      x (axis i) (axis l) (axis j)) = J D.g D.k x j) ∧
    Chart.scalarCurvature (field D.g) x =
      Einstein.ConstraintFields.normSq D.g D.k x + E D.g D.k x := by
  have P := (Local.of_radius D.graph_data).patch
  have h := contractions P (mem_univ x)
  refine ⟨h.1.trans (D.trace x),Annulus.div P (mem_univ x),?_⟩
  rw [scalar P (mem_univ x),h.2,E,add_sub_cancel]

theorem support :
    tsupport (E D.g D.k) ∪ tsupport (J D.g D.k) ⊆ shell := by
  have hc : IsClosed shell := isClosed_Icc.preimage continuous_norm
  rw [tsupport,tsupport,← closure_union]
  apply closure_minimal _ hc
  intro x hx
  by_contra hn
  have h : ‖x‖ ≤ 3/4 ∨ 1 ≤ ‖x‖ := by
    by_cases h : ‖x‖ ≤ 3/4
    · exact Or.inl h
    · exact Or.inr (le_of_not_ge fun hu => hn ⟨(not_le.mp h).le,hu⟩)
  exact hx.elim (fun h₁ => h₁ (vanish D x h).1) (fun h₂ => h₂ (vanish D x h).2)

end Curvature.Initial.Annulus.Auxiliary
