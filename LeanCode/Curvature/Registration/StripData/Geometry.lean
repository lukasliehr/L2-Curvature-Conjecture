import Curvature.Registration.StripData.Basic

/-!
# Isometry through the two faces of a registered strip

For `st:fd188-1:strip-data` the epigraph map gives unique
differentiability even on the past face. This lets us differentiate
the two inverse maps at every point of the strip.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf Model)
open Extension.Classical (Choices Setup ReferenceData)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)

namespace FamilyParameters
variable (p : FamilyParameters)

theorem strip_unique_on {r : ℝ} {h : X → ℝ} (hd : DifferentiableOn ℝ h (ball 0 r))
    (hn : ∀ x : X, ‖x‖ < r → h x < 0) : UniqueDiffOn ℝ {z : Model | ‖z.2‖ < r ∧ z.1 ∈ Icc (h z.2) 0} := by
  rintro ⟨s,x⟩ ⟨hx,hs,hs'⟩
  have hx' : x ∈ ball (0:X) r := mem_ball_zero_iff.mpr hx
  have hh := hd.differentiableAt (isOpen_ball.mem_nhds hx')
  change h x ≤ s at hs
  rcases hs.eq_or_lt with rfl|hs
  · let z : Model := (0,x)
    let f := fun u : Model => (u.1 + h u.2,u.2)
    let U := {u : Model | ‖u.2‖ < r ∧ u.1 + h u.2 < 0}
    have hu : U ∈ 𝓝 z := by
      have hh' : ContinuousAt (fun u : Model => h u.2) z :=
        hh.continuousAt.comp continuousAt_snd
      exact inter_mem (continuousAt_snd.norm.eventually (gt_mem_nhds (show ‖z.2‖ < r from hx)))
        ((continuousAt_fst.add hh').eventually (gt_mem_nhds (show z.1 + h z.2 < 0 by
          simpa [z] using hn x hx)))
    have h₀ : UniqueDiffWithinAt ℝ (Ici (0:ℝ) ×ˢ (univ : Set X)) z :=
      ((uniqueDiffOn_Ici _).prod uniqueDiffOn_univ) _ ⟨show (0:ℝ) ≤ 0 from le_rfl,mem_univ _⟩
    let L := ((ContinuousLinearMap.fst ℝ ℝ X) +
      (fderiv ℝ h x).comp (ContinuousLinearMap.snd ℝ ℝ X)).prod (ContinuousLinearMap.snd ℝ ℝ X)
    have hL : HasFDerivAt f L z :=
      (hasFDerivAt_fst.add (hh.hasFDerivAt.comp z hasFDerivAt_snd)).prodMk hasFDerivAt_snd
    have hl : Function.Surjective L := by
      rintro ⟨t,v⟩
      exact ⟨(t - fderiv ℝ h x v,v),Prod.ext (sub_add_cancel _ _) rfl⟩
    have H := hL.hasFDerivWithinAt.uniqueDiffWithinAt (h₀.inter hu) hl.denseRange
    rw [show f z = (h x,x) from Prod.ext (zero_add _) rfl] at H
    exact H.mono (image_subset_iff.mpr fun _ hy => ⟨hy.2.1,le_add_of_nonneg_left hy.1.1,hy.2.2.le⟩)
  · let z : Model := (s,x)
    have hh' : ContinuousAt (fun u : Model => h u.2) z :=
      hh.continuousAt.comp continuousAt_snd
    have hu : {u : Model | ‖u.2‖ < r ∧ h u.2 < u.1} ∈ 𝓝 z :=
      inter_mem (continuousAt_snd.norm.eventually (gt_mem_nhds (show ‖z.2‖ < r from hx)))
        (Tendsto.eventually_lt hh'.tendsto continuousAt_fst.tendsto (show h z.2 < z.1 from hs))
    have H : UniqueDiffWithinAt ℝ (Iic (0:ℝ) ×ˢ (univ : Set X)) z :=
      ((uniqueDiffOn_Iic _).prod uniqueDiffOn_univ) _ ⟨hs',mem_univ _⟩
    exact (H.inter hu).mono fun _ hy => ⟨hy.2.1,hy.2.2.le,hy.1.1⟩

theorem strip_unique {h : X → ℝ} (hd : DifferentiableOn ℝ h (ball 0 p.R₂))
    (hn : ∀ x : X, ‖x‖ < p.R₂ → h x < 0) : UniqueDiffOn ℝ (p.strip h) :=
  strip_unique_on hd hn

end FamilyParameters

namespace StripData
variable {K v₀ η : ℝ} {W : StripWindow K v₀} {p : FamilyParameters}
    {c : Choices} {s : Setup c} {D : ReferenceData s}
    {B : SignedWitness true p.M η} {q : W.Original W.b} {ψ : StripCap W B.R}
    (Z : StripData W p D B q ψ)

abbrev domain := p.strip Z.h
def Ω := p.region W.d Z.h
def ΓU := Z.embedding.graph p.RU
def ΓV := Z.embedding.graph p.RV
def pb (_Z : StripData W p D B q ψ) := ψ.symm ∘ B.R.ι
def outer (_Z : StripData W p D B q ψ) := (ψ.symm ∘ B.R.ι) '' ball (0:X) p.R₂
def U (_Z : StripData W p D B q ψ) := W.transport W.a W.b ⁻¹' ((ψ.symm ∘ B.R.ι) '' ball (0:X) p.R₂)

theorem height_smooth : ContDiffOn ℝ ∞ Z.h (ball 0 p.R₂) := by
  obtain ⟨_,_,hs,hc,_⟩ := Z.regular
  exact hc.mono (ball_subset_closedBall.trans hs)

theorem height {x : X} (hx : ‖x‖ ≤ p.R₂) :
    Z.h x ∈ Ioo (-(FamilyParameters.C * W.d)) 0 := by
  obtain ⟨_,_,hs,_,hh⟩ := Z.regular
  exact hh x (hs (mem_closedBall_zero_iff.mpr hx))

theorem unique : UniqueDiffOn ℝ Z.domain :=
  p.strip_unique (Z.height_smooth.differentiableOn (by simp)) fun _ hx => (Z.height hx.le).2

theorem included {z : Model} (hz : z ∈ Z.domain) : z.1 ∈ B.R.J.carrier := by
  have hl := (p.terminal_bounds W.d_pos Z.size.1 Z.short Z.size.2).2.2
  exact ⟨show (-1:ℝ) ≤ z.1 by linarith [(Z.height hz.1.le).1,hz.2.1],hz.2.2⟩

theorem graph_mem {x : X} (hx : ‖x‖ < p.R₂) : (Z.h x,x) ∈ Z.domain :=
  ⟨hx,le_rfl,(Z.height hx.le).2.le⟩

theorem cap_mem {x : X} (hx : ‖x‖ < p.R₂) : (0,x) ∈ Z.domain :=
  ⟨hx,(Z.height hx.le).2.le,le_rfl⟩

theorem isEmbedding : Topology.IsEmbedding (Z.domain.restrict Z.embedding.Φ) := by
  let f : Z.domain → Z.embedding.O :=
    fun z => ⟨Z.embedding.Φ z.val,Z.embedding.maps z.property⟩
  have hc : Continuous f := continuous_induced_rng.mpr
    (continuousOn_iff_continuous_restrict.mp Z.embedding.smooth.continuousOn)
  let g : Z.embedding.O → Model :=
    fun y => (B.R.τ (Z.embedding.Ψ y.val),B.R.P (Z.embedding.Ψ y.val))
  have hg : Continuous g := (B.R.slab.clock_smooth.continuous.prodMk
    B.R.readout.2.continuous).comp
      (continuousOn_iff_continuous_restrict.mp Z.embedding.isometry.smooth.continuousOn)
  have he : g ∘ f = Subtype.val := by
    funext z
    let t : B.R.J := ⟨z.val.1,Z.included z.property⟩
    change (B.R.τ (Z.embedding.Ψ (Z.embedding.Φ z.val)),
      B.R.P (Z.embedding.Ψ (Z.embedding.Φ z.val))) = z.val
    rw [Z.embedding.inverse _ z.property]
    exact Prod.ext (B.R.Y_time t.property z.val.2) (B.R.product_left t z.val.2)
  exact Topology.IsEmbedding.subtypeVal.comp
    (Topology.IsEmbedding.of_comp hc hg (he.symm ▸ Topology.IsEmbedding.subtypeVal))

theorem differential {z : Model} (hz : z ∈ Z.domain) (u : Model) :
    mfderiv A A Z.embedding.Ψ (Z.embedding.Φ z)
        (mfderivWithin D₄ A Z.embedding.Φ Z.domain z u) =
      mfderivWithin D₄ A B.R.Y Z.domain z u := by
  have H := mfderiv_comp_mfderivWithin z
    (Z.embedding.isometry.differentiable (Z.embedding.maps hz))
    ((Z.embedding.smooth _ hz).mdifferentiableWithinAt (by simp))
    (Z.unique _ hz).uniqueMDiffWithinAt
  have he : EqOn (Z.embedding.Ψ ∘ Z.embedding.Φ) B.R.Y Z.domain :=
    fun z h => Z.embedding.inverse z h
  rw [mfderivWithin_congr_of_mem (fun _ h => he h) hz] at H
  exact (DFunLike.congr_fun H u).symm

theorem metric_pullback {z : Model} (hz : z ∈ Z.domain) (u v : Model) :
    W.metric (Z.embedding.Φ z) (mfderivWithin D₄ A Z.embedding.Φ Z.domain z u)
      (mfderivWithin D₄ A Z.embedding.Φ Z.domain z v) =
    B.R.g (B.R.Y z) (mfderivWithin D₄ A B.R.Y Z.domain z u)
      (mfderivWithin D₄ A B.R.Y Z.domain z v) := by
  rw [Z.embedding.isometry.metric _ (Z.embedding.maps hz),Z.differential hz,
    Z.differential hz,Z.embedding.inverse z hz]

end StripData
end Curvature.Registration
