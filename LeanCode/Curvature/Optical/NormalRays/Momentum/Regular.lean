import Curvature.Optical.NormalRays.Symbol
import Curvature.Optical.NormalRays.Basic

/-!
# Spatial derivatives and substitution at the caps

For `st:fd031-1:phase-momentum` the local momentum equation must be
smooth on a relative neighbourhood of a given ray point. Spatial
derivatives of the extension agree with the actual derivatives of
the original slices throughout that neighbourhood.
-/

open Filter Set Manifold IsManifold
open scoped Curvature.Optical.Slab Manifold ContDiff Topology
noncomputable section

namespace Curvature.Optical

open Angular (Sphere Space ChartPlane)
open Parabolic (spatialDeriv)
open Slab (side Germ Smooth)
open Exterior.ScaledPhase (reindex germ_pair)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 550000

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {I J : Set ℝ} {a : ℝ × E → F} {f : ℝ × F → G} {z : ℝ × E}

theorem Slab.Germ.substitute (hf : Germ J f (z.1,a z)) (ha : Germ I a z)
    (hz : z ∈ side I E) (hIJ : I ⊆ J) : Germ I (fun y => f (y.1,a y)) z := by
  obtain ⟨U,u,ho,hu,hd,he⟩ := ha.open_extension
  obtain ⟨V,v,hv,hy,hw,hh⟩ := hf.open_extension
  let b := fun y : ℝ × E => (y.1,u y)
  have hb : ContDiffOn ℝ ∞ b U := contDiffOn_fst.prodMk hd
  refine Slab.germ_iff.mpr ⟨U ∩ b ⁻¹' V,v ∘ b,hb.continuousOn.isOpen_inter_preimage ho hv,
    ⟨hu,show b z ∈ V by unfold b; rwa [he ⟨hz,hu⟩]⟩,
    hw.comp (hb.mono inter_subset_left) fun _ h => h.2,?_⟩
  intro y h
  have H := hh (show b y ∈ side J F ∩ V from ⟨⟨hIJ h.1.1,mem_univ _⟩,h.2.2⟩)
  exact H.trans (congrArg (fun p => f (y.1,p)) (he ⟨h.1,h.2.1⟩))

theorem Slab.spatial_extension {U : Set (ℝ × E)} {u : ℝ × E → F}
    (ho : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) (he : EqOn u a (side I E ∩ U))
    (hz : z ∈ side I E ∩ U) :
    (fderiv ℝ u z).comp (ContinuousLinearMap.inr ℝ ℝ E) = spatialDeriv a z := by
  have hd := hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2
  have h : u ∘ (fun y => (z.1,y)) =ᶠ[𝓝 z.2] (fun y => a (z.1,y)) := by
    filter_upwards [hd.continuousAt (ho.mem_nhds hz.2)] with y hy
    exact he ⟨⟨hz.1.1,mem_univ _⟩,hy⟩
  have hf := ((hu.contDiffAt (ho.mem_nhds hz.2)).differentiableAt (by simp)).hasFDerivAt
  rw [spatialDeriv,← h.fderiv_eq,(hf.comp z.2 hd).fderiv]

theorem Slab.Germ.spatial (ha : Germ I a z) : Germ I (spatialDeriv a) z := by
  obtain ⟨U,u,ho,hz,hu,he⟩ := ha.open_extension
  have hd := hu.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))
  exact Slab.germ_iff.mpr ⟨U,fun p => (fderiv ℝ u p).comp (ContinuousLinearMap.inr ℝ ℝ E),
    ho,hz,hd.clm_comp contDiffOn_const,fun _ hp => Slab.spatial_extension ho hu he hp⟩

namespace NormalData

theorem fixed_angle {u : ℝ × Space × Sphere → E} (h : Slab.SmoothParam Model I u)
    (w : Sphere) : Smooth I (fun z : Event => u (z.1,z.2,w)) := by
  rintro ⟨t,x⟩ ⟨ht,-⟩
  let c := chartAt ChartPlane w
  have hw : w ∈ c.source := mem_chart_source _ _
  have hg : Germ I (fun z : ℝ × Model => u (z.1,z.2.1,c.symm z.2.2)) (t,x,c w) :=
    Slab.product_iff.mp h _ (chart_mem_maximalAtlas x) c (chart_mem_maximalAtlas w)
      t ht x (mem_chart_source _ _) w hw
  let b := fun z : Event => (z.1,z.2,c w)
  have hb : ContDiff ℝ ∞ b := by unfold b; fun_prop
  have hu := reindex (x := (t,x)) hb (I := I) (J := I)
    (fun _ hz => ⟨hz.1,mem_univ _⟩) hg
  change Germ I (fun z : Event => u (z.1,z.2,c.symm (c w))) (t,x) at hu
  rwa [c.left_inv hw] at hu

theorem momentum_smooth {u : Family} (h : Slab.SmoothParam Model I u) (w : Sphere) :
    Smooth I (fun z : Event => momentum u z.1 z.2 w) := by
  intro z hz
  exact (fixed_angle h w z hz).spatial.postcomp hz isOpen_univ (mem_univ _)
    (InnerProductSpace.toDual ℝ Space).symm.contDiff.contDiffOn

variable {B : NormalBounds} {D : NormalData B} {σ : Sign} (R : D.Rays σ) (u : Family)
    (y : Space) (w : Sphere)

def Rays.comparisonField (z : Event) : Space :=
  D.Hx σ z.1 (R.F (z.1,y,w)) z.2 +
    fderiv ℝ (fun x => NormalData.momentum u z.1 x w) (R.F (z.1,y,w))
      (D.Hp σ z.1 (R.F (z.1,y,w)) z.2 - D.Hp σ z.1 (R.F (z.1,y,w)) (R.P (z.1,y,w)))

theorem Rays.comparisonField_germ (hu : D.Phase σ I u) {t : ℝ} (ht : t ∈ I) :
    Germ I (R.comparisonField u y w) (t,R.P (t,y,w)) := by
  let z : Event := (t,R.P (t,y,w))
  have hz : z ∈ side I Space := ⟨ht,mem_univ _⟩
  have ht' := hu.window.subset ht
  have hn := R.nonzero t ht' y w
  have hb : ContDiff ℝ ∞ (fun z : Event => (z.1,y)) := contDiff_fst.prodMk contDiff_const
  have hm : MapsTo (fun z : Event => (z.1,y)) (side I Space) (side (Icc 0 B.L) Space) :=
    fun _ h => ⟨hu.window.subset h.1,mem_univ _⟩
  have hx : Germ I (fun a : Event => R.F (a.1,y,w)) z :=
    reindex (x := z) (f := fun z : Event => R.F (z.1,z.2,w)) hb hm (fixed_angle R.smoothF w _ (hm hz))
  have hp : Germ I (fun a : Event => R.P (a.1,y,w)) z :=
    reindex (x := z) (f := fun z : Event => R.P (z.1,z.2,w)) hb hm (fixed_angle R.smoothP w _ (hm hz))
  have hv : Germ I (fun a : Event => a.2) z :=
    ⟨univ,_,isOpen_univ,mem_univ _,contDiff_snd.contDiffOn,.rfl⟩
  have h₁ := (D.Hx_germ σ ht' (R.F (t,y,w)) hn).substitute (germ_pair hx hv) hz hu.window.subset
  have h₂ := (D.Hp_germ σ ht' (R.F (t,y,w)) hn).substitute (germ_pair hx hv) hz hu.window.subset
  have h₃ := (D.Hp_germ σ ht' (R.F (t,y,w)) hn).substitute (germ_pair hx hp) hz hu.window.subset
  have h₄ := (momentum_smooth hu.smooth w (t,R.F (t,y,w)) ⟨ht,mem_univ _⟩).spatial.substitute
    hx hz (Subset.refl _)
  let c := fun p : Space × (Space →L[ℝ] Space) × Space × Space => p.1 + p.2.1 (p.2.2.1 - p.2.2.2)
  have hc : ContDiff ℝ ∞ c := by unfold c; fun_prop
  exact (germ_pair h₁ (germ_pair h₄ (germ_pair h₂ h₃))).postcomp hz isOpen_univ (mem_univ _)
    hc.contDiffOn

end NormalData
end Curvature.Optical
