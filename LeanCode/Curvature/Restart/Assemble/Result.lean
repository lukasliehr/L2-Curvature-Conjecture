import Curvature.Introduction.Propagation.Local.Cut
import Curvature.Restart.Assemble.Size

/-!
# A common time for all derivative orders

Theorem 132.13 uses a single closed-slab development for all
orders. The complete-interval atlas is retained as a witness
in addition to the local admissibility it implies.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Restart
open Harmonic (X)
open Temporal (Leaf ProductConclusion)
open Propagation (CutDevelopment)
open GraphSlab (lengthSup)
local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓡∂ 4
universe u v

def Realized (D : MaximalData.{v}) (b : ℝ) (H : ℕ → ℝ) : Prop :=
  ∃ P : CutDevelopment.{v,v} D b,
    ProductConclusion R P.g P.J.toDomain P.t ⟨0,P.J.zero⟩ P.ι P.F ∧
    (∃ a : P.dev.space.EndAtlas univ, a.WeightedContinuous) ∧
    ∀ s : P.J, ∀ q : ℕ, lengthSup (P.dev.datum s) + (P.dev.datum s).P q ≤ ENNReal.ofReal (H q)

variable {M : Type v} [TopologicalSpace M] [ChartedSpace TimeCut.Half M]
    [IsManifold R ∞ M] [T2Space M] [SecondCountableTopology M]
    {D : MaximalData.{v}} {J : Time.Forward} {g : BilinearField R M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

theorem realize (d : Development D R J g t ι F) (hd : d.Smooth)
    {b : ℝ} (hJ : J.carrier = Icc 0 b) (ha : d.Admissible)
    (hp : ProductConclusion R g J.toDomain t ⟨0,J.zero⟩ ι F)
    (hw : ∃ a : d.space.EndAtlas univ, a.WeightedContinuous)
    {H : ℕ → ℝ} (hh : ∀ s : J, ∀ q : ℕ, lengthSup (d.datum s) +
      (d.datum s).P q ≤ ENNReal.ofReal (H q)) : Realized D b H := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  let P : CutDevelopment.{v,v} D b := {
    Y := M
    J := J
    carrier := hJ
    t := t
    g := g
    ι := ι
    F := F
    dev := d
    clock := hd
    admissible := ha }
  exact ⟨P,hp,hw,hh⟩

end Curvature.Restart
