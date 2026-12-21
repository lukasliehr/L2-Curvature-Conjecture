import Curvature.Initial.ForcedStrip.VectorTrace.Absorb

/-!
# Tangential elliptic estimate and trace on an incoming graph

Proposition 49.20 (`st:initial-angular:vector-trace-prop`).
The threshold and the estimate constant are chosen before the datum,
the direction, all three ambient fields and the incoming value.
-/

open Set
open scoped ENNReal
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open VectorTrace (Fields resultSize K threshold constant)

theorem vector_trace (CL : ℝ) (hc : 1 ≤ CL) :
    ∃ εH ∈ Ioc (0:ℝ) (2*CL)⁻¹, ∃ C : ℝ, 1 ≤ C ∧
      ∀ {τ : Types} {ε : ℝ} {g k : Field} {F : Phase}, Datum τ CL ε g k F → ε ≤ εH →
      ∀ {w : Sphere} {V : Ambient → Ambient} {T : Ambient → AmbientTensor 0 2}
        {B : Ambient → AmbientTensor 1 1} {c : Ambient}, Fields F g w V T B c ε →
          resultSize F g w V T c ≤ ENNReal.ofReal C * K F g w V T B c ε := by
  obtain ⟨ht,hC⟩ := VectorTrace.constants hc
  refine ⟨threshold CL,ht,constant CL,hC,?_⟩
  intro τ ε g k F H hε w V T B c h
  exact h.estimate H hε

end Curvature.Initial.ForcedStrip
