import Curvature.LowReference.Bilinear.Contraction
import Curvature.LowReference.CoreData.LabelNorms
import Curvature.Strategy.Selected.Scalar

/-!
# Scalar tests of the reference slab in the labels

For `st:fd180-2:bilinear`. A smooth function ψ on the prefix `[0,r]` of a selected datum is read on
the product of the labels. The norm of `A∂ψ` is the one on the product. On every full face of the
two phases the norm of the section gradient is at most `𝔉_r(ψ)`, because the birth 0 belongs to the
family. On every slice, the caps included, the norm of the spatial gradient is at most `𝔈_r(ψ)`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.Trilinear

open Angular (Space Sphere)
open Bel (ChartPoint ChartSmooth)
open Initial.Annulus (Parameters)
open Optical.Lapse (slab)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase.Interval
open Strategy (Phases Slab)
open Strategy.Provisional (Choices Geometry)
open Strategy.Selected (Datum Numbers)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A₄" => 𝓡∂ 4

universe u

/-- Local extensions of a function on the slab. -/
theorem slab_smooth {s : ℝ} {f : ChartPoint → ℝ} (h : ChartSmooth (slab s) f) :
    Optical.Slab.Smooth (Icc 0 s) f := fun z hz => by
  obtain ⟨g,D,ho,hzD,hg,he⟩ := h z hz
  exact Optical.Slab.germ_iff.mpr ⟨D,g,ho,hzD,hg,he⟩

section Faces

variable {S : Slab.{u}} (P : Phases S) (hS : S.τ ≤ 1) {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ)

/-- The full faces occur in the supremum `𝔉_s` with the birth 0. -/
theorem full_level_le (ψ : (S.restrict h₀ hs).M → ℝ) (σ : Sign) (θ : Sphere) (v : ℝ) :
    eLpNorm (((P.restrict h₀ hs).signed σ θ).null.angularLength ψ) 2
      (((P.restrict h₀ hs).signed σ θ).face v) ≤ P.sliceFlux hS h₀ hs ψ := by
  let γ : Strategy.FixedIndex S := (σ,⟨0,le_rfl,S.positive⟩)
  refine le_trans (le_of_eq ?_) (le_iSup_of_le γ (le_iSup_of_le θ (le_iSup_of_le v le_rfl)))
  have h : {p | (S.restrict h₀ hs).t p ∈ Icc γ.2.val (S.restrict h₀ hs).τ} = univ :=
    eq_univ_of_forall fun p => (S.restrict h₀ hs).maximal.onto.subset (mem_range_self p)
  rw [P.prefix_measure hS,h,Measure.restrict_univ]

end Faces

/-- The two forms of the volume measure on the product. -/
theorem volume_product {S d : ℝ} (G : Geometry S d) :
    G.dV = Optical.PhaseSlab.slabVolume G.product :=
  G.labelled_vol.symm.trans (CapCore.vol_labels G)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : Choices p} {q : Numbers} (Y : Datum.{u} P q) {r : ℝ} (hr : r ∈ Ioc 0 Y.S)

/-- A smooth function on a prefix of the reference slab in the labels. -/
theorem scalar_test {ψ : (Y.R.S.initial hr).M → ℝ} (hψ : SmoothScalar A₄ ψ) :
    ∃ f : ChartPoint → ℝ, ContDiffOn ℝ ∞ f (slab r) ∧
      Y.R.transport hr.1 hr.2 ψ = (Y.geometry.restrict hr).bulk
        (fun (a : Strategy.Pair) z => ∑ j : Fin 3, (Y.geometry.restrict hr).pairs (j,a) z *
          (Y.geometry.restrict hr).ds f j z) ∧
      (∀ (σ : Sign) (θ : Sphere) (v : ℝ),
        eLpNorm (((Y.geometry.restrict hr).phases.signed σ θ).null.angularLength (f ∘ incl)) 2
          ((Y.geometry.restrict hr).phases.face σ θ v) ≤ Y.R.flux hr.1 hr.2 ψ) ∧
      ∀ t ∈ Icc 0 r, (Y.geometry.restrict hr).leafSize t 2 ((Y.geometry.restrict hr).ds f) ≤
        Y.R.energy hr.1 hr.2 ψ := by
  let G := Y.geometry.restrict hr
  let F := Y.R.S.prefixMap Y.R.label hr
  let f : ChartPoint → ℝ := fun z => ψ (F z)
  have hP := Y.R.S.prefixMap_product Y.R.label hr
  have hf : Optical.Slab.Smooth (Icc 0 r) f :=
    slab_smooth (Optical.Lapse.Labels.scalar_smooth hP hψ)
  have hc : ContDiffOn ℝ ∞ f (slab r) := hf.smooth
  have he : Y.pushed hr f = ψ := funext fun x => by
    obtain ⟨y,rfl⟩ := hP.onto x
    exact Y.R.S.pushScalar_apply Y.R.label hr f ⟨y.1.property,mem_univ _⟩
  refine ⟨f,hc,?_,fun σ θ v => ?_,fun t ht => ?_⟩
  · have h := Y.transport_eq hr hf
    rw [he] at h
    refine h.symm.trans ?_
    exact congrArg (fun μ => eLpNorm (Optical.Lapse.Framed.len (G.transportArray f)) 2 μ)
      (volume_product G).symm
  · have hs : σ.val*(σ.val*v) = v := by
      rw [← mul_assoc,Dispersive.Rays.TransportedDatum.sign_sq,one_mul]
    have hg := Strategy.Provisional.level_gradient G.phases G.time G.vacuum G.maximal σ θ hc
      (σ.val*v)
    rw [hs] at hg
    refine hg.trans_le ?_
    refine (Y.R.phases.prefix_level Y.R.label hr G.time G.vacuum G.maximal hψ (fun _ _ => rfl) hc
      σ θ v).symm.trans_le ?_
    exact full_level_le Y.R.phases Y.R.time hr.1 hr.2 ψ σ θ v
  · have h := Y.energy_eq hr hf
    rw [he] at h
    rw [← h]
    exact le_iSup₂ (f := fun t (_ : t ∈ Icc 0 r) => G.leafSize t 2 (G.ds f)) t ht

/-- The test on the full slab `[0,S]`, where the restricted product is the original one. -/
theorem full_test (h₀ : 0 < Y.S) {ψ : (Y.R.S.restrict h₀ le_rfl).M → ℝ} (hψ : SmoothScalar A₄ ψ) :
    ∃ f : ChartPoint → ℝ, ContDiffOn ℝ ∞ f (slab Y.S) ∧
      Y.R.transport h₀ le_rfl ψ = Y.geometry.bulk
        (fun (a : Strategy.Pair) z => ∑ j : Fin 3, Y.geometry.pairs (j,a) z *
          Y.geometry.ds f j z) ∧
      (∀ (σ : Sign) (θ : Sphere) (v : ℝ),
        eLpNorm ((Y.geometry.phases.signed σ θ).null.angularLength (f ∘ incl)) 2
          (Y.geometry.phases.face σ θ v) ≤ Y.R.flux h₀ le_rfl ψ) ∧
      ∀ t ∈ Icc 0 Y.S, Y.geometry.leafSize t 2 (Y.geometry.ds f) ≤ Y.R.energy h₀ le_rfl ψ :=
  scalar_test Y ⟨h₀,le_rfl⟩ hψ

end Curvature.LowReference.Trilinear
