import Curvature.Registration.Family.Geometry.Transport

/-!
# The independent family bounds at the prescribed constants

For st:a2-registered-family:windows keep every field of the chosen
strip. The sole numerical changes are to weaken the metric, slope
and tilt bounds to the common factor 9A, and to include the lower
height bound.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf Model)
open Extension.Classical (Choices Setup ReferenceData)
open ScalarRegion (column)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)

namespace StripData
variable {K v₀ η : ℝ} {W : StripWindow K v₀} {p : FamilyParameters}
    {c : Choices} {s : Setup c} {D : ReferenceData s}
    {B : SignedWitness true p.M η} {q : W.Original W.b} {ψ : StripCap W B.R}
    (Z : StripData W p D B q ψ)

variable (N : ℕ)

theorem coordinate_slice {z : Model} (hz : z ∈ SpatialCap.slab) :
    SpatialCap.Comparable (p.familyConstants N).Λ (pullForm (column 0) (B.R.coordMetric z)) := by
  intro v
  let s : B.R.J := ⟨z.1,hz.1⟩
  have he : pullForm (column 0) (B.R.coordMetric z) v v =
      inducedField S S (B.R.label s) (B.R.γ s) z.2 v v :=
    B.R.frame_spatial_norm s z.2 v
  have hb := B.comparable rfl s z.2 v
  have hm := (p.family_comparison N).1
  have hn := zero_lt_one.trans_le p.one_le
  have hi := (inv_le_inv₀ (p.familyConstants N).Λ_pos hn).mpr hm
  rw [he]
  exact ⟨(mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans hb.1,
    hb.2.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))⟩

def familyGeometry : FamilyGeometry W (p.familyConstants N) B.R ψ where
  length := ⟨mul_pos FamilyParameters.C_pos W.d_pos,
    (p.terminal_bounds W.d_pos Z.size.1 Z.short Z.size.2).2.2⟩
  terminal_radius := p.family_radius N Z.short
  h := Z.h
  regular := by
    obtain ⟨U,ho,hsub,hs,hh⟩ := Z.regular
    exact ⟨U,ho,hsub,hs,fun x hx => ⟨(hh x hx).1.le,(hh x hx).2⟩⟩
  Φ := Z.embedding.Φ
  smooth := Z.embedding.smooth
  germs := Z.embedding.germs
  embedding := Z.isEmbedding
  isometry _ hz := Z.coordinate_isometry hz
  oriented _ hz := Z.coordinate_orientation hz
  lower := Z.embedding.past
  pa := Z.pa
  past := Z.past
  terminal := Z.terminal
  target _ hx := Z.patch.covers _ (mem_closedBall_zero_iff.mpr hx.le)
  cap_normal _ hx := Z.coordinate_cap hx
  speed := StripData.speed (p := p) (B := B)
  slice_comparison _ hz := coordinate_slice (p := p) (B := B) N hz
  slope x hx := (Z.slope x (mem_ball_zero_iff.mp hx)).trans (p.family_comparison N).2.1
  T₀ := Z.coordinateNormal
  unit _ hx := (Z.coordinate_normal ((mem_ball_zero_iff.mp hx).trans p.radii.2.2.2.2.1)).1
  normal _ hx := (Z.coordinate_normal ((mem_ball_zero_iff.mp hx).trans p.radii.2.2.2.2.1)).2.1
  future _ hx := (Z.coordinate_normal ((mem_ball_zero_iff.mp hx).trans p.radii.2.2.2.2.1)).2.2.1
  tilt _ hx := (Z.coordinate_normal ((mem_ball_zero_iff.mp hx).trans
    p.radii.2.2.2.2.1)).2.2.2.trans (p.family_comparison N).2.2
  comparison x hx v := by
    have hh := (mem_ball_zero_iff.mp hx).trans p.radii.2.2.2.2.1
    rw [Z.coordinate_graph hh]
    exact Z.metric x hh v
  pullback := Z.pullback
  displacement := Z.displacement

end StripData
end Curvature.Registration
