import Curvature.Registration.Prefix.JetEnergy.Array
import Curvature.Registration.Prefix.Induction.Sums
import Curvature.Registration.Family.Member.Scaling
import Curvature.Calculus.Overlap

/-!
# The original terminal leaf and the actual zero cuts

For st:fd195-2:induction, Step 3, every inner coordinate ball lies
in the closed zero cut. Transfer the observer, the higher ambient
jet and the volume using the same cap chart at every order, then
sum by the covering direction of the overlap lemma.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Extension.Classical (Choices Setup)
open Harmonic (X)
open Sequence (ellTwo)
attribute [local instance] Temporal.Space.leaf_countable

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀}

namespace Family.Base

variable {A : SignedReference s cStar Cext M η} (I : Base W F A) (C : I.Configuration)

theorem terminal_included : ball (0:X) F.Rin ⊆ C.setting.region.cut 0 := by
  intro x hx
  change ((0:ℝ),x) ∈ C.setting.region.Ω
  rw [← I.comparison_Ω C,I.region_eq]
  exact I.G.terminal_sub ⟨x,hx,rfl⟩

theorem terminal_measure :
    I.G.inducedB.restrict (ball (0:X) F.Rin) = (I.coord.μ 0).restrict (ball (0:X) F.Rin) := by
  unfold FamilyGeometry.inducedB Caps.induced SpatialCap.Cylinder.μ
  rw [restrict_withDensity measurableSet_ball,restrict_withDensity measurableSet_ball,
    Measure.restrict_restrict_of_subset (ball_subset_ball (F.inner.trans F.R₁_lt).le)]
  rfl

theorem terminal_integral (q : ℕ) :
    (∫⁻ p in I.G.inner, W.leafSq W.b q p ∂W.leafVolume W.b) =
      eLpNorm (fun x => I.jetArray q (0,x)) 2
        ((I.coord.μ 0).restrict (ball 0 F.Rin)) ^ 2 := by
  rw [← (I.G.caps q).1,I.terminal_measure,← eLpNorm_norm,← Family.integral_sq]
  apply lintegral_congr
  intro x
  rw [I.cap.R.capSq_eq,I.array_length]
  rfl

theorem terminal_integral_le (q : ℕ) :
    (∫⁻ p in I.G.inner, W.leafSq W.b q p ∂W.leafVolume W.b) ≤
      eLpNorm (fun x => I.jetArray q (0,x)) 2
        ((I.coord.μ 0).restrict (C.setting.region.cut 0)) ^ 2 := by
  rw [I.terminal_integral q]
  exact pow_le_pow_left₀ zero_le
    (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (I.terminal_included C))) _

end Family.Base

namespace Family.Registered

variable {A : SignedReference s cStar Cext M η} {ι : Type*} (P : Registered W F A ι)

theorem terminal_cover (q : ℕ) :
    eLpNorm ((W.scaledLeaf W.b W.scale).WLength q) 2 (W.leafVolume W.b) ^ 2 ≤
      ∑' i, ∫⁻ p in (P.I i).G.inner, W.leafSq W.b q p ∂W.leafVolume W.b := by
  letI := P.index
  rw [← Family.integral_sq]
  exact lintegral_cover _ (W.leafSq_measurable W.b q)
    (fun i => (P.I i).open_inner.measurableSet) P.overlap.covers

theorem terminal_order (q : ℕ) {B : ℝ≥0∞} {a : ι → ℝ≥0∞}
    (h : ∀ i, eLpNorm (fun x => (P.I i).jetArray q (0,x)) 2
      (((P.I i).coord.μ 0).restrict ((P.comparison i).setting.region.cut 0)) ≤ B * a i) :
    eLpNorm ((W.scaledLeaf W.b W.scale).WLength q) 2 (W.leafVolume W.b) ≤ B * ellTwo a := by
  rw [← Prefix.Induction.ell_scale]
  apply Regional.le_of_square
  rw [Prefix.Induction.ell_square]
  exact (P.terminal_cover q).trans (ENNReal.tsum_le_tsum fun i =>
    ((P.I i).terminal_integral_le (P.comparison i) q).trans (pow_le_pow_left₀ zero_le (h i) _))

end Family.Registered
end Curvature.Registration
