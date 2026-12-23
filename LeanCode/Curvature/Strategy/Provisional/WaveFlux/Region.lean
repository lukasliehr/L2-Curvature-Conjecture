import Curvature.Geometry.ComparableCoordinates
import Curvature.Strategy.Provisional.Normal
import Curvature.Strategy.Provisional.Ordinary.FaceMeasure
import Curvature.Strategy.Provisional.WaveFlux.Strip

/-!
# The signed region of prefix inputs as an optical region

For `st:fd152-2:wave-flux`. Prefix inputs with a metric comparison are a normal product with
complete leaves, and `w = -σu_σ` satisfies `Tw = |∇w| > 0`. The measures `dμ_t`, `n dt dμ_t` and
`n dt dA_t` of the labelled strip correspond to the ones of this normal product under the
inclusion in `ℝ × ℝ³`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Optical.PhaseSlab (sliceVolume sliceVolume_eq)
open ProductSlab (Window)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "S₃" => 𝓘(ℝ,Space)

namespace WaveFlux

/-- A function with extensions in the Cartesian labels has them in all charts. -/
theorem smoothParam_space {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Set ℝ}
    {f : Event → F} (hf : Slab.Smooth I f) : Slab.SmoothParam Space I f :=
  .of_charts fun t ht x => ⟨chartAt Space x,chart_mem_maximalAtlas x,mem_chart_source Space x,
    hf (t,x) ⟨ht,mem_univ _⟩⟩

section Measures
variable {S d : ℝ} (G : Geometry S d) (W : Window S)

variable {G W} in
theorem lapse_labels (q : W.J × Space) : G.labelled.n W q = G.n (incl q) := by
  change Curvature.lapse A (G.labelled.metric W) (cutClock W.J) q = _
  rw [← strip_field]
  exact (strip G W).lapse_eq q

private theorem volume_congr {g g' : BilinearField S₃ Space} (h : g = g')
    (hg : IsRiemannian S₃ g) (hg' : IsRiemannian S₃ g') :
    hg.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ) =
      hg'.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ) := by
  subst h
  rfl

/-- The volume `dμ_t` of the labelled product is the slice volume of the normal slab. -/
theorem volume_labels (r : W.J) :
    G.labelled.μ (G.labelled.time W r) = sliceVolume G.product r.val := by
  have hr : r.val ∈ G.times.carrier := W.sub r.property
  rw [sliceVolume_eq G.product (EuclideanSpace.basisFun (Fin 3) ℝ) hr]
  refine volume_congr ?_ (G.labelled.riemannian (G.labelled.time W r)) (G.product.riemannian _ hr)
  funext x
  exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
    G.slice_metric (G.labelled.time W r) x v w

theorem incl_measurableEmbedding (J : Time.Domain) :
    MeasurableEmbedding (incl : J × Space → Event) := by
  refine incl_embedding.measurableEmbedding ?_
  have h : range (incl : J × Space → Event) = J.carrier ×ˢ univ := by
    ext p
    exact ⟨fun ⟨q,hq⟩ => hq ▸ ⟨q.1.property,mem_univ _⟩,fun hp => ⟨(⟨p.1,hp.1⟩,p.2),rfl⟩⟩
  rw [h]
  exact J.connected.measurableSet.prod .univ

end Measures
end WaveFlux

variable {c : Extension.Classical.Choices} {A₀ : Extension.Classical.Setup c} {p : Parameters A₀}
    {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S d Λ : ℝ} {z : Sizes}
    (I : Inputs P D hs S d z) (hc : Compared I.toFramed Λ)

namespace Inputs

/-- Prefix inputs with a comparison of the metric as a normal product of the optical integration.
The comparison gives complete leaves. -/
def normalProduct : ProductSlab.NormalProduct Space Space where
  S := S
  pos := I.length
  slab := I.product
  complete t ht := (ComparableCoordinates.complete (I.product.riemannian t ht) hc.one_le
    fun x v => hc (t,x) ⟨ht,mem_univ _⟩ v).2.2.2.2
  lapse t ht x := ⟨I.half (t,x) ⟨ht,mem_univ _⟩,(I.lapse (t,x) ⟨ht,mem_univ _⟩).trans (by norm_num)⟩
  K := max I.second_bounded.choose 0
  K_nonneg := le_max_right _ _
  second t ht x := (I.second_bounded.choose_spec t ht x).trans (le_max_left _ _)

/-- The function `w = -v_σ(·,θ)`, with `Tw = |∇w| > 0`. -/
def optical (σ : Sign) (θ : Sphere) : (I.normalProduct hc).OpticalFunction where
  w := (I.transported.phase σ).phase θ
  smooth := WaveFlux.smoothParam_space fun y hy => (I.phases.phase_slab σ θ y hy).postcomp
    (a := fun r => -(σ.val * r)) hy isOpen_univ (mem_univ _)
      (contDiff_const.mul contDiff_id).neg.contDiffOn
  equation y hy := (I.transported.phase σ).rate_eq hy.1 (mem_univ θ)
  positive y hy := by
    have h := (I.transported.phase σ).positive y hy.1 θ (mem_univ θ)
    exact ((I.transported.phase σ).rate_eq hy.1 (mem_univ θ)).le.trans_lt' h

variable (W : Window S) (σ : Sign) (θ : Sphere)

variable {W} in
theorem optical_labels (q : W.J × Space) :
    (I.optical hc σ θ).w (incl q) = I.labelled.w W σ θ q := (neg_mul _ _).symm

end Inputs

namespace WaveFlux
variable (W : Window S) (σ : Sign) (θ : Sphere)

theorem window_bounds : 0 ≤ W.a ∧ W.b ≤ S :=
  ⟨(W.sub (left_mem_Icc.mpr W.lt.le)).1,(W.sub (right_mem_Icc.mpr W.lt.le)).2⟩

/-- The spacetime measure of the labelled strip is `dV` over the strip. -/
theorem vol_map : (I.labelled.vol W).map incl =
    (I.normalProduct hc).dV.restrict (Icc W.a W.b ×ˢ univ) := by
  have hm : MeasurableSet (Icc W.a W.b ×ˢ (univ : Set Space)) := measurableSet_Icc.prod .univ
  have hi : Measurable (incl : W.J × Space → Event) := incl_continuous.measurable
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hi,← lintegral_indicator hm,
    (I.normalProduct hc).lintegral_dV (hf.indicator hm)]
  refine (I.labelled.lintegral_vol W (hf.comp hi)).trans ?_
  let F (t : ℝ) : ℝ≥0∞ := ∫⁻ x, f (t,x) * ENNReal.ofReal (I.n (t,x)) ∂sliceVolume I.product t
  have h₁ : (∫⁻ r : W.J, ∫⁻ x, (f ∘ incl) (r,x) * ENNReal.ofReal (I.labelled.n W (r,x))
      ∂I.labelled.μ (I.labelled.time W r) ∂W.dt) = ∫⁻ r : W.J, F r ∂W.dt :=
    lintegral_congr fun r => by
      rw [volume_labels]
      exact lintegral_congr fun x => by rw [lapse_labels]; rfl
  rw [h₁,ProductSlab.Window.lintegral_dt]
  have h₂ (t : ℝ) : (∫⁻ x, (Icc W.a W.b ×ˢ univ).indicator f (t,x) *
      ENNReal.ofReal ((I.normalProduct hc).slab.n (t,x)) ∂sliceVolume (I.normalProduct hc).slab t) =
        (Icc W.a W.b).indicator F t := by
    by_cases ht : t ∈ Icc W.a W.b
    · rw [indicator_of_mem ht]
      refine lintegral_congr fun x => ?_
      rw [indicator_of_mem (show (t,x) ∈ Icc W.a W.b ×ˢ univ from ⟨ht,mem_univ _⟩)]
      rfl
    · rw [indicator_of_notMem ht]
      refine (lintegral_congr fun x => ?_).trans lintegral_zero
      rw [indicator_of_notMem fun h : (t,x) ∈ Icc W.a W.b ×ˢ (univ : Set Space) => ht h.1,zero_mul]
  simp only [h₂]
  rw [setLIntegral_indicator measurableSet_Icc]
  exact congrArg (fun s => ∫⁻ t in s, F t) (inter_eq_left.mpr W.sub).symm

end WaveFlux
end Curvature.Strategy.Provisional
