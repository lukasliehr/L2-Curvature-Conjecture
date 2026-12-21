import Curvature.Harmonic.SmallCarrier.Model
import Curvature.Harmonic.SmallCarrier.Radius
import Curvature.Harmonic.SmallCarrier.Measure

/-!
# One normalized constant for all carrier universes

Step 1 of `sc:harmonic:radius-theorem`. Apply the normalized bound in
Type 0 to the transported manifold. The designated centre, compact ball,
Ricci norm, lower-volume comparisons and harmonic radius are transported
by the same diffeomorphism. The constant is unchanged.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic

local notation "I" => 𝓘(ℝ, X)

namespace SmallCarrier

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace X N] [IsManifold I ∞ M] [IsManifold I ∞ N]
    (e : Diffeomorph I I N M ∞) {g : BilinearField I M} (hg : IsRiemannian I g)

theorem compact_ball {q : N} {r : ℝ} (hk : IsCompact (closedBall hg (e q) r)) :
    IsCompact (closedBall (riemannian e hg) q r) := by
  rw [← closedBall_image e hg q r] at hk
  have hh := hk.image e.symm.continuous
  rwa [e.symm_image_image] at hh

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]

theorem noncollapse {q : N} {r v : ℝ} (h : Noncollapse hg (e q) r v) :
    Noncollapse (riemannian e hg) q r v := by
  refine ⟨h.1,h.2.1,fun x s hs hsub => ?_⟩
  have he := Set.image_mono (f := ⇑e) hsub
  rw [ball_image e hg,ball_image e hg] at he
  rw [volume_image e hg,ball_image e hg]
  exact h.2.2 (e x) s hs he

end SmallCarrier

universe u

/-- It suffices to prove the normalized estimate for small carriers.
The input may lie in any universe. -/
theorem normalized_lift {v ε c : ℝ} (h : Normalized.{0} v ε c) :
    Normalized.{u} v ε c := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro M _ _ _ _ _ _ _ _ g hg p hk hP hv
  obtain ⟨N,tN,cN,mN,⟨e⟩⟩ := SmallCarrier.model M
  letI : T2Space N := e.toHomeomorph.symm.t2Space
  letI : SecondCountableTopology N := e.toHomeomorph.secondCountableTopology
  letI : ConnectedSpace N := e.toHomeomorph.connectedSpace_iff.mpr inferInstance
  letI : MeasurableSpace N := borel N
  letI : BorelSpace N := ⟨rfl⟩
  obtain ⟨q,rfl⟩ := (show Function.Surjective e from e.surjective) p
  rw [← SmallCarrier.radius_eq e hg q ε]
  refine h.2.2.2 N _ (SmallCarrier.riemannian e hg) q
    (SmallCarrier.compact_ball e hg hk) ?_ (SmallCarrier.noncollapse e hg hv)
  rwa [SmallCarrier.ricciSize_image e hg,SmallCarrier.ball_image e hg]

end Curvature.Harmonic
