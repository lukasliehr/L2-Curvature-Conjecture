import Curvature.Registration.Global.Scales.Basic
import Curvature.Registration.Global.Scales.Window

/-!
# Registered families at the chosen comparison scales

Definition 120.20 (`st:fm181-3:scales`). The chosen family uses the
original labelled clock interval and the original transport. Its
construction needs no positive-order bound or admissibility assumption.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Global
open Harmonic (X)
open Temporal (Leaf)
open Extension.Classical (Choices Setup)
local notation "S₃" => 𝓘(ℝ,X)
universe u v w z a b

namespace Scales
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ}
    (S : Scales.{u,v,w,z,a,b} s cStar Cext M η)

variable {E : Type v} {H : Type w} {Y : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace Y] [ChartedSpace H Y]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ Y]
    [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I Y}
    {t : Y → ℝ} {ι : D.M → Y} {F : ℝ × D.M → Y}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)
    (h : d.Standing) (hL : d.ConditionL) (b : J) (hb : 0 < b.val)
    (hp : d.Provisional K v₀ (Icc ⟨0,J.zero⟩ b))

def window : StripWindow.{u,v,w,z} K v₀ :=
  prefixWindow d h hL b hb hp (S.r_pos hp.nonnegative hp.positive)

theorem transport :
    let W := S.window d h hL b hb hp
    W.transport W.a W.b = d.transport b :=
  prefix_transport d h hL b hb hp _

theorem family (ht : b.val ≤ S.cΩ * S.r hp.nonnegative hp.positive) :
    ∃ Z : Set (Leaf J.toDomain t b),
      Nonempty (Family.Registered (S.window d h hL b hb hp) S.F S.signed Z) := by
  refine S.W.families hp.nonnegative hp.positive S.size (S.window d h hL b hb hp)
    S.signed (S.r_le_registered hp.nonnegative hp.positive) ?_
  change b.val - 0 ≤ S.W.c * S.r hp.nonnegative hp.positive
  rw [sub_zero]
  exact (S.short hp.nonnegative hp.positive ht).1

end Scales
end Curvature.Registration.Global
