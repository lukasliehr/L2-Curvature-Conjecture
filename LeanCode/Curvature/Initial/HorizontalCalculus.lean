import Curvature.Initial.HorizontalCalculus.Leaf
import Curvature.Initial.HorizontalCompletion

/-!
# Horizontal calculus on a single trial prefix

Lemma 49.32, `st:fd062-2:products`. The time interval includes
both endpoints. The threshold one suffices independently of d and
the finite tensor list. The angular application uses the very same
directionwise assertion via `assemble`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalCalculus
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase Types Slot)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize Charts Acts CompactTest)
open ForcedStrip.Measurable (testMap dense)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Local (rotate)
open Continuity (Incoming)
open RicciCoordinates (Mat)

theorem calculus {C ε d s CL : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s) {T : Types} (hc : budget T C d ≤ CL) :
    OnLeaf T CL g F w s :=
  onLeaf h hc (HorizontalCompletion.extend h)
    (HorizontalCompletion.first h) (HorizontalCompletion.derivative h)

variable {C₀ ε d CL : ℝ} {T : Types} {g k : Field} {F : Phase} {w : Sphere} {S : WithTop ℝ}

theorem result {u : Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    (H : TrialPrefix C₀ ε g k (F.Q w) u 2 d) (hs : d^2 * ε ≤ 1)
    (he : EqOn (F.f w) u.solution.f (box 2)) (hc : constant T C₀ d ≤ CL) :
    Result T CL ε g F w := by
  have hh (s) (ht : s ∈ times 2) := HorizontalGraph.leafData H hs he ht
  have hl := Costs.lower (T := T) (C := HorizontalGraph.constant C₀)
    (D := HorizontalDerivatives.cost (HorizontalGraph.constant C₀)) (d := d) hc
  exact ⟨fun _ _ _ => rfl,fun _ hφ => Time.estimate hφ hh hl.2.2.1,
    fun s ht => calculus (hh s ht) hc⟩

theorem single {Q : Mat 3} {u : Incoming (rotate Q g) (rotate Q k) S}
    (H : TrialPrefix C₀ ε g k Q u 2 d) (hs : d^2 * ε ≤ 1)
    (hc : constant T C₀ d ≤ CL) :
    ∃ (F : Phase) (w : Sphere), F.Q w = Q ∧ F.f w = u.solution.f ∧
      F.dt w = u.solution.dt ∧ Result T CL ε g F w := by
  obtain ⟨F,w,hQ,hf,ht⟩ := HorizontalGraph.realization H
  refine ⟨F,w,hQ,hf,ht,?_⟩
  subst Q
  exact result H hs (fun z _ => congrFun hf z) hc

theorem uniform (C₀ d : ℝ) (_h : 1 ≤ C₀) (_hd : 2 ≤ d) (T : Types) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ τ ∈ Ioc (0:ℝ) 1,
      ∀ {ε : ℝ} {g k : Field} {Q : Mat 3} {S : WithTop ℝ}
        {u : Incoming (rotate Q g) (rotate Q k) S},
      TrialPrefix C₀ ε g k Q u 2 d → d^2 * ε ≤ τ →
        ∃ (F : Phase) (w : Sphere), F.Q w = Q ∧ F.f w = u.solution.f ∧
          F.dt w = u.solution.dt ∧ Result T K ε g F w :=
  ⟨constant T C₀ d,constant_one T C₀ d,1,⟨one_pos,le_rfl⟩,fun H hs => single H hs le_rfl⟩

end Curvature.Initial.HorizontalCalculus
