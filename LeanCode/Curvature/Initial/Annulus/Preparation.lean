import Curvature.Initial.Annulus.Preparation.Assembly
import Curvature.Initial.Annulus.Auxiliary

/-!
# One low preparation for the incoming and angular estimates

Lemma 45.2 (`st:initial-cont:normalized-preparation`). After
fixing the parameters and the data constant, choose the angular
bound once. All data below the given threshold use that bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.Annulus

open Extension.Classical (Choices Setup)
open Parabolic.Graph (point)
open Parabolic.Continuation.Threshold (ε)

variable {c : Choices} {S : Setup c}

theorem normalized_preparation (p : Parameters S) {C : ℝ} (hc : 1 ≤ C) :
    ∃ CS : ℝ, 1 ≤ CS ∧ ∀ D : CutoffInput p, 0 < D.d.η.toReal →
      D.d.η.toReal ≤ min 1 (ε / (3*√2*C)) →
      Preparation.low D.g D.k ≤ ENNReal.ofReal (C * D.d.η.toReal) →
      Continuity.Prepared (√2*C) D.d.η.toReal D.g D.k ∧
      ForcedStrip.S1 CS D.d.η.toReal D.g D.k ∧
      ∀ y, D.g (point y (-2)) = 1 ∧ D.k (point y (-2)) = 0 := by
  obtain ⟨CD,CH,L,hD,_,_,h⟩ := Auxiliary.auxiliary p
  exact ⟨Preparation.constant C CD,le_trans (by norm_num : (1:ℝ) ≤ 64)
    (Preparation.constant_ge hc hD),fun D => Preparation.assembly (h D) hc hD⟩

end Curvature.Initial.Annulus
