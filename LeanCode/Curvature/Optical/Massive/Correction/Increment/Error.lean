import Curvature.Optical.Massive.Correction.Increment

/-!
# Removing the torsion correction from a frozen derivative

Since L is the ordinary gradient minus the fixed rotation of the
torsion product, one subtracts that same product from the defect
relative to L to obtain the defect relative to the ordinary gradient.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Massive.Correction.Increment

open Sharp (X)
open Heat.Parameter (Time)
open Sobolev (Gradient Hs L2Class)
open Graph (Models)
open FaceTraces (CovectorData L V G)

attribute [local instance] InnerProductSpace.complexToReal

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
    {C₀ h η s B C : ℝ} (H : Face C₀ h η s E Y) (hc : h + η ≤ (2*C₀)⁻¹)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] (D : Block W)
    {M : ∀ t, Models D ((H.family hc).slice t) C} {z : CovectorData s B}
    (hz : ∀ t, ⇑(FaceTraces.value (z.z t)) =ᵐ[volume] fun x => zeta H.toSetting (t,x))

include hz in
theorem error_ae (t : Time s) (ξ : V W) (w : L2Class 2 (G W)) (g : X → G W)
    (ha : ⇑(w - L (M t) (Λ D) (z.z t) ξ) =ᵐ[volume] g) :
    ⇑(w - FaceTraces.grad (M t) ξ) =ᵐ[volume] fun x =>
      g x - b D (zeta H.toSetting (t,x)) (Hs.physical zero_le_one ξ x) := by
  let T := FaceTraces.tensor (z.z t) ξ
  have he : w - FaceTraces.grad (M t) ξ =
      (w - L (M t) (Λ D) (z.z t) ξ) - (Λ D).compLpL 2 volume T := by
    change _ = w - (FaceTraces.grad (M t) ξ - (Λ D).compLpL 2 volume T) - _
    abel
  rw [he]
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [ha, (Λ D).coeFn_compLpL T, FaceTraces.tensor_ae (z.z t) ξ, hz t]
    with x hx hV ht hh
  change T x = _ at ht
  rw [Pi.sub_apply,hx,hV,ht,FaceTraces.pair,hh]
  rfl

end Curvature.Optical.Massive.Correction.Increment
