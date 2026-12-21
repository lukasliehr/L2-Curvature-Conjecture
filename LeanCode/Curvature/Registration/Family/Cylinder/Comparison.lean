import Curvature.Registration.Family.Cylinder.Basic
import Curvature.Registration.Family.Phases

/-!
# Full phase faces and actual connection size

Definition 125.5(ii) (`st:fm188-1:family`). The index is the branch,
angle and arbitrary real level of the same phases as the signed
witness. No relation between numerical constants is added to the
definition of a family.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Leaf Model)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)

namespace Family
open Angular (Sphere)

variable {K v₀ η M : ℝ} {W : StripWindow K v₀} {F : FamilyConstants}
    (B : SignedWitness true M η) {ψ : StripCap W B.R}
    (G : FamilyGeometry W F B.R ψ) (hs : F.C' * η ∈ Ioc (0:ℝ) 1)

structure Comparison where
  faces : Fin 2 → Sphere → ℝ → SpatialCap.Face (cylinder B G hs)
  face_v : ∀ i θ v, (faces i θ v).v = v
  face_y : ∀ i θ v, ∀ z ∈ SpatialCap.slab, (faces i θ v).y z.1 z.2 =
    UnitPhase.rotate θ ((B.phases i).spatial θ (B.R.Y z))
  face_L : ∀ i θ v, ∀ z ∈ SpatialCap.slab,
    B.R.frame z.1 z.2 ((faces i θ v).L z) = (B.phases i).L θ (B.R.Y z)
  face_level : ∀ i θ v, (faces i θ v).level =
    {z ∈ SpatialCap.slab | (B.phases i).u θ (B.R.Y z) = v}
  face_section : ∀ i θ v t, (faces i θ v).closedSection t =
    {x : X | t ∈ SpatialCap.times ∧ (B.phases i).u θ (B.R.Y (t,x)) = v} ∩
      closedBall 0 (F.radius W.d t)
  small : (cylinder B G hs).Small

variable {B G hs}

/-- The cylinder in (ii) keeps precisely the two complete families
of null faces, independent of all time restrictions in field (iii). -/
def Comparison.setting (h : Comparison B G hs) :
    SpatialCap.Setting (G.capParameters hs) (Fin 2 × Sphere × ℝ) where
  cylinder := cylinder B G hs
  region := region B G hs
  faces b := h.faces b.1 b.2.1 b.2.2
  small := h.small

end Family
end Curvature.Registration
