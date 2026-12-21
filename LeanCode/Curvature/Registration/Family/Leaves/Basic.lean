import Curvature.Registration.Family.Leaves.Charts

/-!
# A smooth section of the strip corestricted to a full time leaf

For st:fd188-2:caps use the same factorization of the ambient
differential for both cap graphs. The leaf is the original fibre,
and its pulled back metric carries the registration scale.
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

open Temporal (inclusion)
open TopologicalSpace

namespace FamilyGeometry
variable {K v₀ : ℝ} {W : StripWindow K v₀} {F : FamilyConstants}
    {R : UnitSlab true} {ψ : StripCap W R} (G : FamilyGeometry W F R ψ)

structure CapMap (G : FamilyGeometry W F R ψ) (s : W.J) (f : X → ℝ)
    (P : X → W.Original s) (D : Set X) : Prop where
  openSet : IsOpen D
  smooth : ContDiffOn ℝ ∞ f D
  maps : MapsTo (fun x => (f x,x)) D G.domain
  agrees : ∀ x ∈ D, (G.Φ (f x,x)).val = (P x).val

namespace CapMap
variable {G} {s : W.J} {f : X → ℝ} {P : X → W.Original s} {D : Set X}
    (c : G.CapMap s f P D) {x : X}

include c in
theorem injective : InjOn P D := by
  intro x hx y hy he
  have hh : G.Φ (f x,x) = G.Φ (f y,y) :=
    Subtype.ext ((c.agrees x hx).trans ((congrArg Subtype.val he).trans (c.agrees y hy).symm))
  have hi := G.embedding.injective (a₁ := ⟨_,c.maps hx⟩) (a₂ := ⟨_,c.maps hy⟩) hh
  exact congrArg (fun z : G.domain => z.val.2) hi

include c in
theorem ambient_smooth :
    ContMDiffOn S W.I ∞ (inclusion W.J.toDomain W.t s ∘ P) D := by
  have hφ := W.chart.smooth.comp_contMDiffOn G.smooth
  exact (hφ.comp (contMDiffOn_iff_contDiffOn.mpr (c.smooth.prodMk contDiffOn_id))
    c.maps).congr (fun _ hx => (c.agrees _ hx).symm)

include c in
theorem leaf_smooth : ContMDiffOn S S ∞ P D := by
  intro x hx
  have hf := c.ambient_smooth.contMDiffAt (c.openSet.mem_nhds hx)
  have hc : ContinuousAt P x := tendsto_subtype_rng.mpr hf.continuousAt
  obtain ⟨a,χ,hχ,hp,he⟩ := W.dev.space.inclusion_chart s (P x)
  have hc' : ContMDiffAt S D₄ ∞ (a.e ∘ (inclusion W.J.toDomain W.t s ∘ P)) x :=
    (a.smooth a.mem).comp x hf
  have hχ' : ContMDiffAt S S ∞ (χ ∘ P) x := by
    have hs : ContMDiff D₄ S ∞ (Prod.snd : Model → X) := contDiff_snd.contMDiff
    apply ((hs _).comp x hc').congr_of_eventuallyEq
    filter_upwards [hc.eventually he] with y hy
    exact (congrArg Prod.snd hy).symm
  apply ContMDiffAt.contMDiffWithinAt
  apply ((contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hp)).comp x hχ'
    ).congr_of_eventuallyEq
  filter_upwards [hc.preimage_mem_nhds (χ.open_source.mem_nhds hp)] with y hy
  exact (χ.left_inv hy).symm

include c in
theorem tangent (hx : x ∈ D) (v : X) :
    mfderiv S W.I (inclusion W.J.toDomain W.t s) (P x) (mfderiv S S P x v) =
      G.physicalD (f x,x) (column (fderiv ℝ f x) v) := by
  let i : X → Model := fun y => (f y,y)
  have hn := c.openSet.mem_nhds hx
  have hi : HasFDerivAt i (column (fderiv ℝ f x)) x :=
    ((c.smooth.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_id _)
  have hp := (c.leaf_smooth.contMDiffAt hn).mdifferentiableAt (by simp)
  have hd : MDifferentiableWithinAt D₄ W.I (Subtype.val ∘ G.Φ) G.domain (i x) :=
    ((W.chart.smooth.comp_contMDiffOn G.smooth) _ (c.maps hx)).mdifferentiableWithinAt (by simp)
  have hU := (uniqueDiffWithinAt_of_mem_nhds (𝕜 := ℝ) hn).uniqueMDiffWithinAt
  have H := mfderivWithin_comp (f := i) x hd
    hi.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt c.maps hU
  have he : (Subtype.val ∘ G.Φ) ∘ i =ᶠ[𝓝 x] inclusion W.J.toDomain W.t s ∘ P :=
    eventually_of_mem hn fun _ hy => c.agrees _ hy
  rw [mfderivWithin_of_mem_nhds hn,mfderivWithin_of_mem_nhds hn,mfderiv_eq_fderiv,hi.fderiv,
    he.mfderiv_eq,mfderiv_comp _ ((W.dev.space.slab.smooth s).mdifferentiable (by simp) _) hp] at H
  exact (DFunLike.congr_fun H v).trans
    (DFunLike.congr_fun (G.physicalD_eq (c.maps hx)).symm (column (fderiv ℝ f x) v))

include c in
theorem parameter : Parametrization P D := by
  refine ⟨c.openSet,c.leaf_smooth,c.injective,?_⟩
  intro x hx u v huv
  have he := (c.tangent hx u).symm.trans ((congrArg
    (mfderiv S W.I (inclusion W.J.toDomain W.t s) (P x)) huv).trans (c.tangent hx v))
  exact congrArg Prod.snd ((G.physicalD_invertible (c.maps hx)).injective he)

theorem form (hx : x ∈ D) (v w : X) :
    c.parameter.chart.form ((W.r^2)⁻¹ • W.g₀ s) x v w =
      R.coordMetric (f x,x) (column (fderiv ℝ f x) v) (column (fderiv ℝ f x) w) := by
  rw [MetricCoordinates.form_apply,c.parameter.chart_deriv hx]
  change ((W.r^2)⁻¹ • W.g) (P x).val
    (mfderiv S W.I (inclusion W.J.toDomain W.t s) (P x) (mfderiv S S P x v))
    (mfderiv S W.I (inclusion W.J.toDomain W.t s) (P x) (mfderiv S S P x w)) = _
  rw [c.tangent hx,c.tangent hx,← c.agrees _ hx]
  exact G.physical_metric (c.maps hx) _ _

include c in
theorem tangent_range (hx : x ∈ D) (u : TangentSpace W.I (P x).val) :
    (∃ v : X, G.physicalD (f x,x) (column (fderiv ℝ f x) v) = u) ↔
      mvfderiv W.I W.t (P x).val u = 0 := by
  have H := W.dev.space.slab.tangent_eq_ker s (P x)
  constructor
  · rintro ⟨v,hv⟩
    rw [← c.tangent hx] at hv
    exact hv ▸ W.dev.space.slab.dt_slice s (P x) (mfderiv S S P x v)
  · intro hu
    have hu' : u ∈ LinearMap.range
        (mfderiv S W.I (inclusion W.J.toDomain W.t s) (P x)).toLinearMap := by
      rw [H]
      exact hu
    obtain ⟨w,hw⟩ := hu'
    obtain ⟨v,hv⟩ := c.parameter.chart.paramD_surjective hx w
    rw [c.parameter.chart_deriv hx] at hv
    exact ⟨v,(c.tangent hx v).symm.trans
      ((congrArg (mfderiv S W.I (inclusion W.J.toDomain W.t s) (P x)) hv).trans hw)⟩

end CapMap
end FamilyGeometry
end Curvature.Registration
