import Curvature.Optical.Massive.Correction.Increment.Estimate
import Curvature.Optical.Massive.Correction.Bilinear.Formula
import Curvature.Optical.Massive.FaceTraces.Bounds

/-!
# The coefficient increment for the actual corrected operator

A fixed H¹ input has the same value and weak coordinate derivatives
in every slice. Identify both endpoints with those same spatial
jets before applying the integrated bound.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Massive.Correction.Increment

open Sharp (X Cutoff)
open Heat.Parameter (Time)
open Sobolev (Gradient Hs HasWeakGradient L2Class)
open Sobolev.VectorDistribution (L1Loc)
open Graph (Models)
open FaceTraces (CovectorData Pointwise grad L V)

attribute [local instance] InnerProductSpace.complexToReal

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
    {C₀ h η s N B C : ℝ} (H : Face C₀ h η s E Y) (hc : h + η ≤ (2*C₀)⁻¹) (χ : Cutoff)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] (D : Block W)
    {M : ∀ t, Models D ((H.family hc).slice t) C} {z : CovectorData s B}
    (hz : ∀ t, ⇑(FaceTraces.value (z.z t)) =ᵐ[volume] fun x => zeta H.toSetting (t,x))
    {u : V W} {p v w : L2Class 2 (Gradient 2 W)}

theorem rows_ae (hp : HasWeakGradient ⊤ (Hs.physical zero_le_one u) p) (t : Time s) :
    ⇑(grad (M t) u) =ᵐ[volume] fun x =>
      rows H.toSetting D (Hs.physical zero_le_one u x) (p x) (t,x) := by
  have he : Slice.Morrey.GradientEq D (atTime H.toSetting t) u (grad (M t) u) := by
    intro φ i
    rw [show grad (M t) u = Hs.physical le_rfl ((M t).gradient.out u) from
      (Hs.physical_zero _).symm]
    change (L1Loc.injection (Graph.physical le_rfl ((M t).gradient.out u))).val φ i = _
    rw [Graph.physical_as,(M t).gradient.out_test]
    rfl
  filter_upwards [ae_all_iff.mpr (he.row hp)] with x hx
  refine PiLp.ext fun i => ?_
  rw [hx]
  change _ = covariant H.toSetting D i _ _ _
  rw [covariant,Commutator.connection_eq]
  rfl

include hz in
theorem values_ae (hp : HasWeakGradient ⊤ (Hs.physical zero_le_one u) p) (t : Time s) :
    ⇑(L (M t) (Λ D) (z.z t) u) =ᵐ[volume] fun x =>
      values H.toSetting D (Hs.physical zero_le_one u x) (p x) (t,x) := by
  let V := FaceTraces.tensor (z.z t) u
  change ⇑(grad (M t) u - (Λ D).compLpL 2 volume V) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_sub (grad (M t) u) ((Λ D).compLpL 2 volume V),
    (Λ D).coeFn_compLpL V, FaceTraces.tensor_ae (z.z t) u, hz t,
    rows_ae H hc D (M := M) hp t] with x hx hV ht he hr
  change V x = _ at ht
  rw [hx,Pi.sub_apply,hV,ht,hr,FaceTraces.pair,he,Bilinear.values_eq,
    Bilinear.twist_apply]
  rfl

include χ hz in
theorem operator (ha : Pointwise u v w N) {a b : Time s} (hab : a ≤ b) :
    ‖L (M b) (Λ D) (z.z b) u - L (M a) (Λ D) (z.z a) u‖ ≤
      cost C₀ D * η * N * ((b:ℝ)-a) := by
  obtain ⟨p,v',w',hp,hu,hp',_,_,hh⟩ := ha
  have h₁ : lpNorm (Hs.physical zero_le_one u) ⊤ volume ≤ N := by
    linarith only [hh, norm_nonneg u, norm_nonneg v', norm_nonneg w',
      show 0 ≤ lpNorm p 4 volume from lpNorm_nonneg]
  have h₂ : lpNorm p 4 volume ≤ N := by
    linarith only [hh, norm_nonneg u, norm_nonneg v', norm_nonneg w',
      show 0 ≤ lpNorm (Hs.physical zero_le_one u) ⊤ volume from lpNorm_nonneg]
  have hN := lpNorm_nonneg.trans h₁
  have he := estimate H hc χ D (Bound.fromLp hu hN h₁) (Bound.fromLp hp' hN h₂) hab
  rw [Lp.norm_def,eLpNorm_congr_ae (Lp.coeFn_sub _ _),
    eLpNorm_congr_ae ((values_ae H hc D (M := M) hz hp b).sub
      (values_ae H hc D (M := M) hz hp a))]
  have hη := (H.slices a).size.1
  have hC := cost_nonneg D H.one
  have hab' : 0 ≤ (b:ℝ)-a := sub_nonneg.mpr hab
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) he

end Curvature.Optical.Massive.Correction.Increment
