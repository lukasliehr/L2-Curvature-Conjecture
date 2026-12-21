import Curvature.WaveAtlas.Local.Normal
import Curvature.WaveAtlas.Compare

/-!
# Evolution on a common-label cylinder

For `st:fd203-3:local` use the same zero-shift product chart
both to identify the initial time derivative and to compare
the spatial metric with its initial value.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas
open Harmonic (X)
open Einstein (point spacetime spacePart metric Sym)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)

namespace Local
open Sobolev (axis)
open Einstein.NormalFlow (slab box)
open Einstein.CanonicalData (Field sliceIn)
open Einstein.Cap.Normal (pulled)

namespace Label
variable {Λ T J : ℝ} {Ω U : Set X} {h k : Field} {G : Einstein.X → Sym 4}
    {P : Patch Λ T J Ω h k G} (A : Label P U) {z : Einstein.X} {x : X} {p : ℝ × X}

def productMetric (p : ℝ × X) : Chart.Form (ℝ × X) :=
  pullForm spacetime.toContinuousLinearMap (metric A.g (spacetime p))

def spatialMetric (p : ℝ × X) := Forms.h A.g (spacetime p)

def n (p : ℝ × X) := Einstein.NormalFlow.lapse G (A.chart (spacetime p))

theorem product_apply (p u v : ℝ × X) :
    A.productMetric p u v = metric A.g (spacetime p) (spacetime u) (spacetime v) := rfl

theorem product_on : Chart.IsMetricOn A.productMetric (box T U) := by
  let L := spacetime.toContinuousLinearMap
  have hc : ContDiffOn ℝ ∞ (metric A.g ∘ spacetime) (box T U) :=
    A.pullback.source.smooth.comp spacetime.contDiff.contDiffOn
      fun _ hp => Einstein.NormalFlow.spacetime_mem.mpr hp
  have he (p : ℝ × X) :
      A.productMetric p = (L.precomp ℝ).comp ((metric A.g (spacetime p)).comp L) := by
    exact ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => rfl
  refine ⟨isOpen_Ioo.prod A.open_base,?_,fun _ hp u v =>
    A.pullback.source.symm _ (Einstein.NormalFlow.spacetime_mem.mpr hp) (L u) (L v),?_⟩
  · rw [funext he]
    exact contDiffOn_const.clm_comp (hc.clm_comp contDiffOn_const)
  · intro p hp
    apply Chart.Form.invertible_of_injective
    intro u v huv
    apply spacetime.injective
    apply (A.pullback.source.invertible _ (Einstein.NormalFlow.spacetime_mem.mpr hp)).injective
    ext w
    obtain ⟨w,rfl⟩ := spacetime.surjective w
    exact DFunLike.congr_fun huv w

theorem block : NormalFoliation.Block (box T U) A.n A.spatialMetric A.productMetric := by
  have hs : MapsTo spacetime (box T U) (slab T U) := fun _ hp => Einstein.NormalFlow.spacetime_mem.mpr hp
  refine ⟨A.product_on,A.wave.lapse_smooth.comp
    (A.pullback.smooth.comp spacetime.contDiff.contDiffOn hs) (A.pullback.mapsTo.comp hs),
    fun _ hp => A.wave.lapse_pos (A.chart_mem (hs hp)),?_,
    fun _ hp => A.positive (hs hp),?_⟩
  · have hc : ContDiffOn ℝ ∞ (metric A.g ∘ spacetime) (box T U) :=
      A.pullback.source.smooth.comp spacetime.contDiff.contDiffOn hs
    have he (p : ℝ × X) :
        A.spatialMetric p = (sliceIn.precomp ℝ).comp ((metric A.g (spacetime p)).comp sliceIn) := by
      exact ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => rfl
    rw [funext he]
    exact contDiffOn_const.clm_comp (hc.clm_comp contDiffOn_const)
  · intro p hp u v
    rw [A.product_apply,A.split (hs hp)]
    simp only [Einstein.spacetime_apply,Einstein.point_time,Einstein.spacePart_point]
    rfl

theorem product_derivative (hp : p ∈ box T U) (v : ℝ × X) :
    fderiv ℝ (A.chart ∘ spacetime) p v =
      fderiv ℝ A.chart (spacetime p) (spacetime v) :=
  DFunLike.congr_fun ((((A.pullback.contDiffAt (Einstein.NormalFlow.spacetime_mem.mpr hp)).differentiableAt (by simp)).hasFDerivAt.comp p spacetime.hasFDerivAt).fderiv) v

def coordinates (hp : p ∈ box T U) :
    Compare.Coordinates (2*Λ) J A.productMetric p where
  D := box T U
  O := slab (2*T) Ω
  G := G
  F := A.chart ∘ spacetime
  mem := hp
  wave := A.wave
  iso := by
    have hs : MapsTo spacetime (box T U) (slab T U) :=
      fun _ hz => Einstein.NormalFlow.spacetime_mem.mpr hz
    refine ⟨A.product_on,A.wave.metric_on,A.pullback.smooth.comp spacetime.contDiff.contDiffOn hs,
      A.product_on.isOpen.uniqueDiffOn,Subset.rfl,A.pullback.mapsTo.comp hs,
      by rw [spacetime.toLinearEquiv.finrank_eq],?_⟩
    intro z hz u v
    rw [A.product_derivative hz,A.product_derivative hz]
    exact A.pullback.metric _ (hs hz) _ _
  clock := fun _ _ => rfl

theorem initial_column (hx : x ∈ U) (v : X) :
    fderiv ℝ A.chart (point 0 x) (sliceIn v) = sliceIn (fderiv ℝ A.e x v) := by
  have hi : point 0 x ∈ slab T U := Einstein.NormalFlow.point_mem.mpr ⟨P.flow_setting.zero,hx⟩
  have h₁ := ((A.pullback.contDiffAt hi).differentiableAt (by simp)).hasFDerivAt.comp x
    sliceIn.hasFDerivAt
  have h₂ := sliceIn.hasFDerivAt.comp x
    ((A.smooth.contDiffAt (A.e.open_source.mem_nhds (A.source.ge hx))).differentiableAt
      (by simp)).hasFDerivAt
  have he : A.chart ∘ point 0 = sliceIn ∘ A.e := funext (A.chart_zero)
  rw [he] at h₁
  exact DFunLike.congr_fun (h₁.unique h₂) v

theorem initial_first (hx : x ∈ U) (u v : X) :
    A.spatialMetric (0,x) u v = Forms.h G (point 0 (A.e x)) (fderiv ℝ A.e x u) (fderiv ℝ A.e x v) := by
  have hp : (0,x) ∈ box T U := ⟨P.flow_setting.zero,hx⟩
  let D := A.coordinates hp
  have he (w : X) : D.spatial w = fderiv ℝ A.e x w := by
    change spacePart (fderiv ℝ (A.chart ∘ spacetime) (0,x) (0,w)) = _
    rw [A.product_derivative hp]
    change spacePart (fderiv ℝ A.chart (point 0 x) (sliceIn w)) = _
    rw [A.initial_column hx,Einstein.CanonicalData.sliceIn_apply,Einstein.spacePart_point]
  rw [D.first_form A.block hp,he,he]
  change Forms.h G (A.chart (point 0 x)) _ _ = _
  rw [A.chart_zero]

theorem initial_second (hx : x ∈ U) (u v : X) :
    NormalFoliation.k A.n A.productMetric (0,x) u v =
      Forms.k G (point 0 (A.e x)) (fderiv ℝ A.e x u) (fderiv ℝ A.e x v) := by
  have hp : (0,x) ∈ box T U := ⟨P.flow_setting.zero,hx⟩
  let D := A.coordinates hp
  have he (w : X) : D.spatial w = fderiv ℝ A.e x w := by
    change spacePart (fderiv ℝ (A.chart ∘ spacetime) (0,x) (0,w)) = _
    rw [A.product_derivative hp]
    change spacePart (fderiv ℝ A.chart (point 0 x) (sliceIn w)) = _
    rw [A.initial_column hx,Einstein.CanonicalData.sliceIn_apply,Einstein.spacePart_point]
  rw [D.second_form A.block hp,he,he]
  change Forms.k G (A.chart (point 0 x)) _ _ = _
  rw [A.chart_zero]

theorem initial_velocity (hx : x ∈ U) (i j : Fin 3) :
    Einstein.spatial (Einstein.jet A.g (point 0 x) 0).val i j =
      -2 * Forms.k G (point 0 (A.e x)) (fderiv ℝ A.e x (axis i)) (fderiv ℝ A.e x (axis j)) := by
  have hp : (0,x) ∈ box T U := ⟨P.flow_setting.zero,hx⟩
  have hi : point 0 x ∈ slab T U := Einstein.NormalFlow.point_mem.mpr ⟨P.flow_setting.zero,hx⟩
  have h₁ := Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval
    ((A.pullback.source.smooth.contDiffAt (A.pullback.source.isOpen.mem_nhds hi)).differentiableAt
      (by simp)).hasFDerivAt (axis i.succ)) (axis j.succ)
  have he : (fun p => A.spatialMetric p (axis i) (axis j)) =
      (fun z => metric A.g z (axis i.succ) (axis j.succ)) ∘ spacetime := by
    funext p
    rw [spatialMetric,Forms.h_apply,Einstein.CanonicalData.sliceIn_axis,
      Einstein.CanonicalData.sliceIn_axis]
    rfl
  have h₂ := DFunLike.congr_fun (h₁.comp (0,x) spacetime.hasFDerivAt).fderiv
    (NormalFoliation.time X)
  rw [← he,NormalFoliation.form_derivative (A.block.dh hp),A.block.metric_evolution hp,
    A.initial_second hx] at h₂
  have hn : A.n (0,x) = 1 := by
    change Einstein.NormalFlow.lapse G (A.chart (point 0 x)) = 1
    rw [A.chart_zero,P.lapse_zero]
  rw [hn,mul_one] at h₂
  have ht := Registration.Gauge.jet_metric A.pullback.source.isOpen A.g_smooth hi 0 i.succ j.succ
  rw [← Einstein.spacetime_time] at ht
  exact ht.symm.trans h₂.symm

end Label
end Local
end Curvature.WaveAtlas
