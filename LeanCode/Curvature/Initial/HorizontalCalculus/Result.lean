import Curvature.Initial.HorizontalCalculus.Basic

/-!
# Directionwise form of the graph and leaf calculus

The estimates of `st:fd062-2:products` concern one direction.
Their quantifiers, including the graph completion and the two
operator extensions, are those of (P2) and (P3). Uniform statements
over directions give the angular strip predicates.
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

open ForcedStrip (Regular Pullback LeafCalculus)
open ForcedStrip.Norms (leafH mixedH leafLp)
open ForcedStrip.Leaf (Embeddings MeasurableRow ComplexField pull hSize hRow Columns Completed
  FirstOrderGraph lpRow columnNorm DotMap SmoothRow coefficient MultiplierMap
  GradientExtension DivergenceExtension CVec Tangent divergence Smooth hessianSize)
open ForcedStrip.Leaf.Layout (Plan)

structure OnLeaf (T : Types) (CL : ℝ) (g : Field) (F : Phase) (w : Sphere) (s : ℝ) : Prop where
  embedding : ∀ {r t}, (r,t) ∈ T.members →
    ∀ u : ComplexField r t, MeasurableRow F w s u → Embeddings CL g F w s u
  scalar : ∀ φ : Ambient → ℂ,
    AEStronglyMeasurable (pull F w s φ) volume → hSize F w s (3/2) φ < ⊤ →
      eLpNorm (pull F w s φ) ⊤ (F.chartArea g w s) ≤ ENNReal.ofReal CL * hSize F w s (3/2) φ
  extend : ∀ {r t}, (r,t) ∈ T.members →
    ∀ u : ComplexField r t, MeasurableRow F w s u → hRow F w s 1 u < ⊤ →
      ∃ z : Columns r t, Completed F g w s u z
  first : ∀ {r t}, (r,t) ∈ T.members →
    ∀ (u : ComplexField r t) (z : Columns r t), FirstOrderGraph F g w s u z →
      lpRow F g w s 2 u < ⊤ → columnNorm F g w s z < ⊤ →
      hRow F w s 1 u ≤ ENNReal.ofReal CL * (lpRow F g w s 2 u + columnNorm F g w s z)
  derivative : ∀ {r t}, (r,t) ∈ T.members →
    ∀ (u : ComplexField r t) (z : Columns r t), FirstOrderGraph F g w s u z →
      hRow F w s 1 u < ⊤ → columnNorm F g w s z ≤ ENNReal.ofReal CL * hRow F w s 1 u
  paired : ∀ {r t : ℕ}, (r,t) ∈ T.members → Nonempty (DotMap CL g F w s r t)
  multiplier : ∀ {r t u v a b : ℕ}, (r,t) ∈ T.members → (u,v) ∈ T.members → (a,b) ∈ T.members →
    ∀ D : Plan r t u v a b, ∀ ρ : ℝ, |ρ| ≤ 1/2 →
    ∀ m : ComplexField r t, SmoothRow F w s m →
      coefficient g F w s m < ⊤ → Nonempty (MultiplierMap CL g F w s ρ m D)
  gradient : ∀ ρ ∈ Icc (-1/2:ℝ) 2, GradientExtension F g w s CL ρ
  div : ∀ ρ ∈ Icc (-1/2:ℝ) (3/2), DivergenceExtension F g w s CL ρ
  classical : ∀ ρ ∈ Icc (-1/2:ℝ) (3/2),
    ∀ v : CVec, SmoothRow F w s v → Tangent F w s v → hRow F w s ρ v < ⊤ →
      hSize F w s (ρ-1) (ForcedStrip.Leaf.divergence F g w v) ≤ ENNReal.ofReal CL * hRow F w s ρ v
  hessian : ∀ φ : Ambient → ℂ, Smooth F w s φ → hSize F w s 2 φ < ⊤ →
    leafLp F g w s 2 (hessianSize F g w φ) ≤ ENNReal.ofReal CL * hSize F w s 2 φ

structure Result (T : Types) (CL ε : ℝ) (g : Field) (F : Phase) (w : Sphere) : Prop where
  isometric : ∀ s ρ φ, leafH F w s ρ φ = size ρ (fun y => (F.pullScalar w φ s y : ℂ))
  estimate : ∀ φ : Ambient → ℝ, Regular (F.S w) φ →
    mixedH F w 2 (1/2) (F.nScalar g w φ) < ⊤ → mixedH F w 2 2 φ < ⊤ →
    F.timeHalf w φ ≤ ENNReal.ofReal CL *
      (mixedH F w 2 (1/2) (F.nScalar g w φ) + ENNReal.ofReal ε * mixedH F w 2 2 φ)
  leaf : ∀ s ∈ times 2, OnLeaf T CL g F w s

theorem assemble {T : Types} {CL ε : ℝ} {g : Field} {F : Phase}
    (h : ∀ w, Result T CL ε g F w) :
    Pullback CL ε g F ∧ LeafCalculus T CL g F :=
  ⟨⟨fun w => (h w).isometric,fun w => (h w).estimate⟩,
    ⟨fun w s hs => (h w).leaf s hs |>.embedding,fun w s hs => (h w).leaf s hs |>.scalar,
      fun w s hs => (h w).leaf s hs |>.extend,fun w s hs => (h w).leaf s hs |>.first,
      fun w s hs => (h w).leaf s hs |>.derivative⟩,
    (fun w s hs => (h w).leaf s hs |>.paired),
    (fun w s hs => (h w).leaf s hs |>.multiplier),
    ⟨fun w s hs => (h w).leaf s hs |>.gradient,fun w s hs => (h w).leaf s hs |>.div,
      fun w s hs => (h w).leaf s hs |>.classical,fun w s hs => (h w).leaf s hs |>.hessian⟩⟩

end Curvature.Initial.HorizontalCalculus
