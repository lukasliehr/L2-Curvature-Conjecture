import Curvature.Strategy.Reference.Bootstrap
import Curvature.Strategy.Selected.PrefixFaces
import Curvature.Strategy.Selected.PrefixNorms

/-!
# The scalar inequality for a selected datum

Lemma `st:fd152-4:scalar`. On every prefix `[0,r]`, `0 < r ≤ S`, the label product of a selected
datum with its original signed phases satisfies the scalar premise with `β = M²ε`. A test function
in the labels is pushed to the restricted reference slab. Its bulk norm and its slice norms are
unchanged. The faces of the reference family start at their births, so that their norms are at most
those of the full signed faces. The reference bootstrap at the time r gives the inequality.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped Curvature.Optical.Slab ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy

open Angular (Space Sphere)
open Bel (ChartPoint)
open Initial.Annulus (Parameters)
open Optical
open Optical.Lapse (slab)
open Optical.NormalizedPhase.Interval
open Provisional (Choices)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A₄" => 𝓡∂ 4
local notation "E₃" => Harmonic.X
local notation "S₃" => 𝓘(ℝ,Harmonic.X)

universe u

namespace Slab

variable (S : Slab.{u}) (Ψ : E₃ ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero) {r : ℝ} (hr : r ∈ Ioc 0 S.τ)

/-- The function on the restricted slab with given values in the labels. -/
def pushScalar (φ : ChartPoint → ℝ) (p : (S.initial hr).M) : ℝ :=
  φ (incl (((S.prefixMap_product Ψ hr).embedding.toHomeomorphOfSurjective
    (S.prefixMap_product Ψ hr).onto).symm p))

theorem pushScalar_apply (φ : ChartPoint → ℝ) {z : ChartPoint} (hz : z ∈ slab r) :
    S.pushScalar Ψ hr φ (S.prefixMap Ψ hr z) = φ z := by
  let e := (S.prefixMap_product Ψ hr).embedding.toHomeomorphOfSurjective
    (S.prefixMap_product Ψ hr).onto
  have h : e.symm (S.prefixMap Ψ hr z) = (⟨z.1,hz.1⟩,z.2) :=
    e.symm_apply_apply ((⟨z.1,hz.1⟩,z.2) : Time.Domain.closedInterval hr.1 × E₃)
  exact congrArg (fun q => φ (incl q)) h

theorem pushScalar_smooth {φ : ChartPoint → ℝ} (hφ : Optical.Slab.Smooth (Icc 0 r) φ) :
    SmoothScalar A₄ (S.pushScalar Ψ hr φ) :=
  Lapse.Labels.scalar_of_labels (S.prefixMap_product Ψ hr) hφ fun _ hz =>
    S.pushScalar_apply Ψ hr φ hz

end Slab

namespace Phases

variable {S : Slab.{u}} (P : Phases S) (Ψ : E₃ ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero) {r : ℝ}
    (hr : r ∈ Ioc 0 S.τ)

/-- The norm of the section gradient on the level `u_σ = v` of the restricted slab is the bulk norm
of `d_Pφ` on the face `v_σ = σv` of the label product. -/
theorem prefix_level (h₁ : r ≤ 1) (hv : (Provisional.cut (S.framed Ψ) hr).Vacuum)
    (hm : (Provisional.cut (S.framed Ψ) hr).Maximal) {ψ : (S.initial hr).M → ℝ}
    (hψ : SmoothScalar A₄ ψ) {φ : ChartPoint → ℝ}
    (h : ∀ z ∈ slab r, φ z = ψ (S.prefixMap Ψ hr z)) (hφ : ContDiffOn ℝ ∞ φ (slab r))
    (σ : Optical.NormalData.Sign) (θ : Sphere) (v : ℝ) :
    eLpNorm (((P.restrict hr.1 hr.2).signed σ θ).null.angularLength ψ) 2
      (((P.restrict hr.1 hr.2).signed σ θ).face v) =
    Provisional.bulkNorm (((P.inLabels Ψ).cut hr).transported h₁ hv hm) σ θ (σ.val*v) r 2
      (Provisional.gradField (((P.inLabels Ψ).cut hr).transported h₁ hv hm) σ θ φ) := by
  have hs : σ.val*(σ.val*v) = v := by
    rw [← mul_assoc,Dispersive.Rays.TransportedDatum.sign_sq,one_mul]
  have hg := Provisional.level_gradient ((P.inLabels Ψ).cut hr) h₁ hv hm σ θ hφ (σ.val*v)
  rw [hs] at hg
  have he : MeasurableEmbedding (S.prefixMap Ψ hr ∘
      (incl : (Provisional.cut (S.framed Ψ) hr).times × E₃ → ChartPoint)) :=
    ((S.prefixMap_product Ψ hr).embedding.toHomeomorphOfSurjective
      (S.prefixMap_product Ψ hr).onto).measurableEmbedding
  rw [← hg,← P.prefix_face Ψ hr σ θ v,he.eLpNorm_map_measure]
  refine congrArg (fun f => eLpNorm f 2 _) (funext fun q => ?_)
  refine (P.prefix_angular Ψ hr σ θ hψ q).symm.trans ?_
  have hq : ψ ∘ S.prefixMap Ψ hr ∘ (incl : (Provisional.cut (S.framed Ψ) hr).times × E₃ → _) =
      φ ∘ incl := funext fun q => by
    have hz : incl q ∈ slab r := ⟨q.1.property,mem_univ _⟩
    exact (h _ hz).symm
  rw [hq]

/-- The norm `𝔉_r` over the births is at most the supremum over the full signed faces. -/
theorem prefix_flux (hS : S.τ ≤ 1) (h₁ : r ≤ 1)
    (hv : (Provisional.cut (S.framed Ψ) hr).Vacuum)
    (hm : (Provisional.cut (S.framed Ψ) hr).Maximal) {ψ : (S.initial hr).M → ℝ}
    (hψ : SmoothScalar A₄ ψ) {φ : ChartPoint → ℝ}
    (h : ∀ z ∈ slab r, φ z = ψ (S.prefixMap Ψ hr z)) (hφ : ContDiffOn ℝ ∞ φ (slab r)) :
    P.sliceFlux hS hr.1 hr.2 ψ ≤ ⨆ (σ : Optical.NormalData.Sign) (θ : Sphere) (c : ℝ),
      Provisional.bulkNorm (((P.inLabels Ψ).cut hr).transported h₁ hv hm) σ θ c r 2
        (Provisional.gradField (((P.inLabels Ψ).cut hr).transported h₁ hv hm) σ θ φ) := by
  refine iSup_le fun γ => iSup_le fun θ => iSup_le fun v => ?_
  rw [P.prefix_measure hS]
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  rw [P.prefix_level Ψ hr h₁ hv hm hψ h hφ γ.1 θ v]
  exact le_iSup_of_le γ.1 (le_iSup_of_le θ (le_iSup_of_le (γ.1.val*v) le_rfl))

end Phases

namespace Selected.Datum

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : Choices p} {q : Numbers} (Y : Datum.{u} P q) {r : ℝ} (hr : r ∈ Ioc 0 Y.S)

/-- The function on the restricted reference slab with the values φ in the labels. -/
def pushed (φ : ChartPoint → ℝ) : (Y.R.S.initial hr).M → ℝ := Y.R.S.pushScalar Y.R.label hr φ

variable {φ : ChartPoint → ℝ} (hφ : Optical.Slab.Smooth (Icc 0 r) φ)
include hφ

theorem pushed_smooth : SmoothScalar A₄ (Y.pushed hr φ) :=
  Y.R.S.pushScalar_smooth Y.R.label hr hφ

omit hφ in
theorem pushed_apply : ∀ z ∈ slab r, φ z = Y.pushed hr φ (Y.R.S.prefixMap Y.R.label hr z) :=
  fun _ hz => (Y.R.S.pushScalar_apply Y.R.label hr φ hz).symm

/-- The bulk norm of the array `A∂φ` is the one of the reference slab. -/
theorem transport_eq : (Y.geometry.restrict hr).transportSize φ =
    Y.R.transport hr.1 hr.2 (Y.pushed hr φ) := by
  let G := Y.geometry.restrict hr
  have hψ := Y.pushed_smooth hr hφ
  have hc : ContDiffOn ℝ ∞ φ (slab r) := hφ.smooth
  have hf (a : Pair) : ContDiffOn ℝ ∞ (G.transportArray φ a) (slab r) :=
    ContDiffOn.sum fun j _ => (G.pairs_smooth (j,a)).mul
      ((hc.fderivWithin G.unique (by simp)).clm_apply (G.e_smooth (Fin.succ j)))
  have hl : ContinuousOn (Lapse.Framed.len (G.transportArray φ)) (slab r) :=
    ContinuousOn.sqrt (continuousOn_finsetSum _ fun a _ => (hf a).continuousOn.pow 2)
  have hT (a : Pair × Unit) :
      Continuous ((Y.R.S.initial hr).transportScalar (Y.pushed hr φ) a) := by
    change Continuous fun p => ∑ j : Fin 3, (Y.R.S.initial hr).A (j,a.1) p *
      (Y.R.S.initial hr).d j.succ (Y.pushed hr φ) p
    exact continuous_finsetSum _ fun j _ =>
      ((Y.R.S.initial hr).conn_smooth _ _ _).mdifferentiable.continuous.mul
        (Slab.d_smooth hψ j.succ).mdifferentiable.continuous
  have hF : Measurable ((Y.R.S.initial hr).len
      ((Y.R.S.initial hr).transportScalar (Y.pushed hr φ))) :=
    (Continuous.sqrt (continuous_finsetSum _ fun a _ => (hT a).pow 2)).measurable
  exact Y.R.S.prefix_bulk Y.R.label hr hF hl fun z hz =>
    Y.R.S.prefix_transport Y.R.label hr hψ (Y.pushed_apply hr) hz G rfl

/-- The slice norms are those of the reference slab. -/
theorem energy_eq : (⨆ t ∈ Icc 0 r, eLpNorm
    (fun x => Lapse.Framed.len ((Y.geometry.restrict hr).ds φ) (t,x)) 2
      ((Y.geometry.restrict hr).leaf t)) = Y.R.energy hr.1 hr.2 (Y.pushed hr φ) := by
  refine iSup_congr fun t => iSup_congr fun ht => ?_
  exact Y.R.S.prefix_slice Y.R.label hr _ (fun z hz =>
    Y.R.S.prefix_gradient Y.R.label hr (Y.pushed_smooth hr hφ) (Y.pushed_apply hr) hz) 2 ht

/-- The norms on the faces of the reference family are at most those on the full signed faces. -/
theorem flux_le : Y.R.flux hr.1 hr.2 (Y.pushed hr φ) ≤
    ⨆ (σ : Optical.NormalData.Sign) (θ : Sphere) (c : ℝ),
      Provisional.bulkNorm (Y.geometry.restrict hr).transported σ θ c r 2
        (Provisional.gradField (Y.geometry.restrict hr).transported σ θ φ) :=
  Y.R.phases.prefix_flux Y.R.label hr Y.R.time (Y.geometry.restrict hr).time
    (Y.geometry.restrict hr).vacuum (Y.geometry.restrict hr).maximal (Y.pushed_smooth hr hφ)
    (Y.pushed_apply hr) hφ.smooth

omit hφ in
/-- **Lemma** `st:fd152-4:scalar`. The product of a selected datum with its original signed phases,
restricted to `[0,r]`, satisfies the scalar premise with `β = M²ε`. -/
theorem scalar : (Y.geometry.restrict hr).ScalarPremise q.β := by
  intro φ hφ _
  have h := Y.bootstrap.scalar hr.1 hr.2 (zero_lt_one.trans_le q.one_le_M) q.scale.1
    (Y.pushed_smooth hr hφ)
  rw [← Y.transport_eq hr hφ] at h
  refine h.trans (mul_le_mul_right ?_ _)
  exact add_le_add (Y.flux_le hr hφ) (Y.energy_eq hr hφ).ge

omit hφ in
/-- The scalar premise for provisional inputs on `[0,r]` with the fields and the original signed
phases of the selected datum. -/
theorem scalar_inputs {z : Provisional.Sizes} (hz : z.β = q.β)
    (I : Provisional.Inputs P Y.input Y.threshold r q.d z)
    (hI : I.toGeometry = Y.geometry.restrict hr) : I.Scalar := by
  rw [Provisional.Inputs.Scalar,hI,hz]
  exact Y.scalar hr

end Selected.Datum
end Curvature.Strategy
