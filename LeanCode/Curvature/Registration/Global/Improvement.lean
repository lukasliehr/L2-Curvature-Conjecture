import Curvature.Registration.Global.Improvement.Bounds
import Curvature.Registration.Family.WindowEnergy

/-!
# Improvement of the provisional bounds

Proposition 120.26 (`st:global-maximal:improvement`). At positive time
one registered family supplies both the energy and the volume comparison.
At time zero we use the exact labelled initial fibre. The argument
requires (L) and the two provisional bounds alone on the closed prefix.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Global.Scales

open Harmonic (X)
open Temporal (Leaf)
open Extension.Classical (Choices Setup)
local notation "S₃" => 𝓘(ℝ,X)
universe u v w z a b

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


theorem improvement (h : d.Standing) (hL : d.ConditionL) (b : J)
    (hp : d.Provisional K v₀ (Icc ⟨0,J.zero⟩ b))
    (ht : b.val ≤ S.T hp.nonnegative hp.positive) :
    S.Bounds d b := by
  rcases (show 0 ≤ b.val from J.nonneg b.property).eq_or_lt with he|hb
  · have hb' : (⟨0,J.zero⟩ : J) = b := Subtype.ext he
    subst b
    exact S.initial_bounds d hL hp
  obtain ⟨h₁,h₂⟩ := S.T_bounds hp.nonnegative hp.positive ht
  obtain ⟨_,⟨P⟩⟩ := S.family d h hL b hb hp h₁
  exact S.bounds_of_pair d hL b hp
    (S.curvature_of_square (P.window_energy S.small S.bulk).2)
    (P.overlap.volume S.cΩ_pos rfl h₁ h₂)

end Curvature.Registration.Global.Scales
