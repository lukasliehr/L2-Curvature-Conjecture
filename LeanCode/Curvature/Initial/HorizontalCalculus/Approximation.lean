import Curvature.Initial.HorizontalCalculus.Pairing
import Curvature.Initial.HorizontalCalculus.Plan

/-!
# Compact approximants for the distribution products

In (P3)(ii) both factors may be approximated simultaneously.
In (P3)(iv) keep the coefficient and contraction plan fixed.
The limiting class is independent of the approximating sequences.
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

open ForcedStrip.Leaf (DotMap MultiplierMap Core dense_core ComplexField)
open ForcedStrip.Leaf.Layout (Plan)

variable {CL b s : ℝ} {F : Phase} {g : Field} {w : Sphere}
    {r t u v a c : ℕ}

theorem approx {ι : Type} [Fintype ι] (z : Row ι b) :
    ∃ Z : ℕ → Row ι b, (∀ n, Z n ∈ Core ι b) ∧ Tendsto Z atTop (𝓝 z) :=
  mem_closure_iff_seq_limit.mp (dense_core _ _ z)

theorem dot_approx (A : DotMap CL g F w s r t)
    (U : Row (Slot r t) (1/2)) (V : Row (Slot r t) (-1/2)) :
    ∃ (U' : ℕ → Row (Slot r t) (1/2)) (V' : ℕ → Row (Slot r t) (-1/2)), (∀ n : ℕ, U' n ∈ Core (Slot r t) (1/2) ∧ V' n ∈ Core (Slot r t) (-1/2)) ∧
      Tendsto U' atTop (𝓝 U) ∧ Tendsto V' atTop (𝓝 V) ∧
      Tendsto (fun n => A.op (U' n) (V' n)) atTop (𝓝 (A.op U V)) := by
  obtain ⟨U',hu,hU⟩ := approx U
  obtain ⟨V',hv,hV⟩ := approx V
  have hc : Continuous (fun z : Row (Slot r t) (1/2) × Row (Slot r t) (-1/2) => A.op z.1 z.2) :=
    (A.op.continuous.comp continuous_fst).clm_apply continuous_snd
  exact ⟨U',V',fun n => ⟨hu n,hv n⟩,hU,hV,(hc.tendsto (U,V)).comp (hU.prodMk_nhds hV)⟩

theorem multiplier_approx {m : ComplexField r t} {D : Plan r t u v a c}
    (A : MultiplierMap CL g F w s b m D) (Z : Row (Slot u v) b) :
    ∃ Z' : ℕ → Row (Slot u v) b, (∀ n, Z' n ∈ Core (Slot u v) b) ∧
      Tendsto Z' atTop (𝓝 Z) ∧ Tendsto (fun n => A.op (Z' n)) atTop (𝓝 (A.op Z)) := by
  obtain ⟨Z',hz,hZ⟩ := approx Z
  exact ⟨Z',hz,hZ,(A.op.continuous.tendsto Z).comp hZ⟩

end Curvature.Initial.HorizontalCalculus
