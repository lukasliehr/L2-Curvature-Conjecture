import Curvature.ProductSlab.CapSeries.PathWeak
import Curvature.ProductSlab.WaveTransfer.Result

/-!
# The atom data of the core data

For Proposition `st:x3-161:short-instantiation`. On a slice with a smooth position the frame fields
`e_iv` and `e_ie_kv` of a graph element are the classical derivatives. Hence the frame maps of the
completed paths extend the first and second spatial frame derivatives of the smooth atoms, and with
band bounds and slice bounds they are fixed-phase atom data with the complex convention.
-/

open Filter MeasureTheory Module Set TopologicalSpace Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Impulse (FrameField ShortChart SmoothPair clamp clamp_of halfWave)
open Restart.Completed (Graph HomOne cov₂ differential)
open Strichartz.FixedFace (WaveData smooth_differential smooth_second)
open Wave (Point)
open Wave.Normal

namespace Impulse.Slab

variable {S Λ : ℝ} (G : Slab S Λ) {θ : Ioc (0:ℝ) 1} {U : Point 3 → ℂ}
  (hU : ContDiffOn ℝ ∞ U (strip 0 S)) {t : ℝ} (ht : t ∈ Icc 0 S)
include hU

include ht in
/-- The field `e_iv` of an element with a smooth position. -/
theorem first_smooth {u : Graph θ}
    (hu : ((Graph.position u).value : Space → ℂ) =ᵐ[volume] fun x => U (t,x)) (i : Fin 3) :
    (FrameField.first i).value G t u =ᵐ[volume] fun x => G.product.d i U (t,x) := by
  filter_upwards [smooth_differential (FixedPhase.slice_smooth hU ht) hu] with x hx
  exact congrArg (fun T : Space →L[ℝ] ℂ => T (G.e i (t,x))) hx

include ht in
/-- The field `e_ie_kv` of an element with a smooth position. -/
theorem second_smooth {u : Graph θ}
    (hu : ((Graph.position u).value : Space → ℂ) =ᵐ[volume] fun x => U (t,x)) (i k : Fin 3) :
    (FrameField.second i k).value G t u =ᵐ[volume]
      fun x => G.product.d i (G.product.d k U) (t,x) := by
  have hs := FixedPhase.slice_smooth hU ht
  filter_upwards [smooth_differential hs hu,smooth_second hs hu] with x h₁ h₂
  have hd : DifferentiableAt ℝ (fderiv ℝ fun y => U (t,y)) x :=
    (hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have he : DifferentiableAt ℝ (fun y : Space => G.e k (t,y)) x :=
    FixedPhase.Product.slice_differentiable (p := (t,x)) (G.smooth_e k) ⟨ht,mem_univ x⟩
  have h₃ : G.product.d i (G.product.d k U) (t,x) =
      fderiv ℝ (fun y => U (t,y)) x (G.frameDeriv i k (t,x)) +
        fderiv ℝ (fderiv ℝ fun y => U (t,y)) x (G.e i (t,x)) (G.e k (t,x)) :=
    congrArg (fun T : Space →L[ℝ] ℂ => T (G.e i (t,x))) (fderiv_clm_apply hd he)
  change cov₂ (Graph.hessian u x) (G.e i (t,x)) (G.e k (t,x)) +
    differential (Graph.position u) x (G.frameDeriv i k (t,x)) = _
  rw [h₁,h₂,h₃,add_comm]

/-- The frame maps of a path with smooth positions are the classical derivatives. -/
theorem frameMap_smooth {y : C(Icc 0 S, Graph θ)} (hy : ∀ r : Icc (0:ℝ) S,
    ((Graph.position (y r)).value : Space → ℂ) =ᵐ[volume] fun x => U (r,x)) (L : ℝ)
    (i k : Fin 3) :
    G.frameMap L (.first i) y =ᵐ[G.volumeOn (cylinder S L)] G.product.d i U ∧
      G.frameMap L (.second i k) y =ᵐ[G.volumeOn (cylinder S L)]
        G.product.d i (G.product.d k U) := by
  have hd (j : Fin 3) := G.product.d_smooth hU j
  have hy' {r : ℝ} (hr : r ∈ Icc 0 S) :
      ((Graph.position (y (clamp G.lt r))).value : Space → ℂ) =ᵐ[volume] fun x => U (r,x) := by
    have h := hy (clamp G.lt r)
    rwa [show clamp G.lt r = ⟨r,hr⟩ from clamp_of G.lt ⟨r,hr⟩] at h ⊢
  constructor
  · refine G.ext_slices L (Lp.aestronglyMeasurable _) (G.product.measurable_on
      (hd i).continuousOn (FixedPhase.cylinder_strip L)) ?_
    filter_upwards [G.frameMap_slices L (.first i) y,ae_restrict_mem measurableSet_Icc] with r h hr
    exact h.trans (ae_restrict_of_ae (G.first_smooth hU hr (hy' hr) i))
  · refine G.ext_slices L (Lp.aestronglyMeasurable _) (G.product.measurable_on
      (G.product.d_smooth (hd k) i).continuousOn (FixedPhase.cylinder_strip L)) ?_
    filter_upwards [G.frameMap_slices L (.second i k) y,ae_restrict_mem measurableSet_Icc]
      with r h hr
    exact h.trans (ae_restrict_of_ae (G.second_smooth hU hr (hy' hr) i k))

end Impulse.Slab

variable {S : ℝ} {D : Data S} {Λ K ε M η : ℝ} {h : WaveData D Λ K ε M η} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X]

namespace CoreData

variable (P : CoreData h X) {N Kb : ℝ} (H : ShortChart D Λ K ε M η N) {ψ : FixedPhase.Partition}
  {A : Point 3 → FixedPhase.Entries} (hA : H.slab.product.Connection A)
  (hE : H.slab.product.Estimates ψ A Kb)

/-- The local derivative maps `k ↦ e_iPk` and `k ↦ e_ie_jPk` are the frame maps of the paths. -/
theorem frame_core (L : ℝ) (i j : Fin 3) (k : X) (f : Space → ℂ × ℂ) (hf : SmoothPair f)
    (he : P.spectral k =ᵐ[volume] f) :
    H.slab.frameMap L (.first i) (P.path k) =ᵐ[H.slab.volumeOn (Impulse.cylinder S L)]
        H.slab.product.d i (halfWave D.phaseAt f) ∧
      H.slab.frameMap L (.second i j) (P.path k) =ᵐ[H.slab.volumeOn (Impulse.cylinder S L)]
        H.slab.product.d i (H.slab.product.d j (halfWave D.phaseAt f)) :=
  H.slab.frameMap_smooth (halfWave_contDiffOn (h := h) hf) (fun r => (P.path_core hf he r).1) L i j

/-- The fixed-phase atom data of the core data on the original product, with the complex
convention. -/
def atoms : FixedPhase.AtomData H.slab.product Kb X where
  Λ := Λ
  regular := H.slab.product_regular
  ψ := ψ
  A := A
  connection := hA
  estimates := hE
  spectral := P.spectral.restrictScalars ℝ
  spectral_injective := P.spectral_injective
  dominated := P.dominated
  core_dense := P.core_dense
  R := .complex
  first L i := ((H.slab.frameMap L (.first i)).comp P.path).restrictScalars ℝ
  second L i j := ((H.slab.frameMap L (.second i j)).comp P.path).restrictScalars ℝ
  first_core L i k f hf he := (P.frame_core H L i i k f hf he).1
  second_core L i j k f hf he := (P.frame_core H L i j k f hf he).2

/-- The local maps are the weak spatial derivatives of the completed position. -/
theorem atoms_realizes (k : X) : (P.atoms H hA hE).Realizes (P.position k) k where
  first i := FixedPhase.path_first H.slab (P.path k) i fun L => ((P.atoms H hA hE).dP_ae L i i k).1
  second i j := FixedPhase.path_second H.slab (P.path k) i j fun L =>
    ((P.atoms H hA hE).dP_ae L i j k).2

end CoreData
end Curvature.ProductSlab
