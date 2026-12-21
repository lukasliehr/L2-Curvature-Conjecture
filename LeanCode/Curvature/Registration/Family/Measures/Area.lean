import Curvature.Registration.Family.Measures.Chart

/-!
# Equality of the two section densities in one level patch

For `st:fm195-2:strip-energy` and `st:a20-low-transfer-masks:balance`,
the ambient derivative of the chart is taken within the slab. Only
the two free coordinates are differentiated in an open set. Equality
of the Gram matrices therefore holds also on a time cap.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.UnitPhase.Face
open Harmonic (X)
open Temporal (Model)
open Angular (Sphere)
open Coarea NullSetting

local notation "A" => 𝓡∂ 4
local notation "D₂" => 𝓘(ℝ,Plane)
local notation "D₄" => 𝓘(ℝ,Model)
local notation "b₂" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {terminal : Bool} {R : UnitSlab terminal} (P : UnitPhase R) (θ : Sphere) (v : ℝ)
    {O : Bel.OpticalChart} (T : Link R O) {Q : Bel.Phase O}
    (C : Bel.Phase.Patch Q v) (r : R.J) (hr : r.val ∈ O.times)
    (hu : EqOn Q.u (P.u θ ∘ T.Y) O.O)

local notation "B" => C.spatialParam r.val
local notation "Z" => sectionChart P θ v T C r hu hr
local notation "H" => P.setting θ
local notation "j" => NullSetting.sectionInclusion H r v

theorem smooth_slice : ContDiffOn ℝ ∞ (C.slice r.val) (B).Y :=
  contDiffOn_const.prodMk (B).X_smooth

include hr in
theorem derivative {y : Plane} (hy : y ∈ (B).Y) :
    mfderiv D₂ A (T.Y ∘ C.slice r.val) y =
      (mfderivWithin D₄ A T.Y O.O (C.slice r.val y)).comp (fderiv ℝ (C.slice r.val) y) := by
  have hn := (B).openY.mem_nhds hy
  have hY := (T.smooth _ (on_slice v C r hr hy)).mdifferentiableWithinAt (by simp)
  have he := mfderivWithin_comp (f := C.slice r.val) y hY
    (((smooth_slice v C r).contDiffAt hn).differentiableAt
      (by simp)).mdifferentiableAt.mdifferentiableWithinAt
    (show MapsTo (C.slice r.val) (B).Y O.O from fun _ h => on_slice v C r hr h)
    (uniqueDiffWithinAt_of_mem_nhds (𝕜 := ℝ) hn).uniqueMDiffWithinAt
  rw [mfderivWithin_of_mem_nhds hn,mfderivWithin_of_mem_nhds hn,mfderiv_eq_fderiv] at he
  exact he

section Parametrization
variable {N : Type*} [TopologicalSpace N] [ChartedSpace Plane N]

set_option maxHeartbeats 600000 in
include hr in
theorem form (Y : MetricCoordinates D₂ N) (i : N → R.M)
    (hi : ContMDiff D₂ A ∞ i)
    {y : Plane} (hy : y ∈ (B).Y) (hn : Y.source ∈ 𝓝 y)
    (he : i ∘ Y.toFun =ᶠ[𝓝 y] T.Y ∘ C.slice r.val) (u w : Plane) :
    Y.form (inducedField D₂ A i R.g) y u w = O.g (C.slice r.val y)
      (fderiv ℝ (C.slice r.val) y u) (fderiv ℝ (C.slice r.val) y w) := by
  have hd := he.mfderiv_eq (I := D₂) (I' := A)
  rw [mfderiv_comp _ (hi.mdifferentiable (by simp) _)
    ((Y.parametrization.contMDiffAt hn).mdifferentiableAt one_ne_zero),
    derivative v T C r hr hy] at hd
  rw [MetricCoordinates.form_apply,inducedField_apply]
  change R.g (i (Y.toFun y))
    ((mfderiv D₂ A i (Y.toFun y)).comp (Y.paramD y) u)
    ((mfderiv D₂ A i (Y.toFun y)).comp (Y.paramD y) w) = _
  erw [MetricCoordinates.paramD,mfderivWithin_of_mem_nhds hn,hd,
    show i (Y.toFun y) = T.Y (C.slice r.val y) from he.eq_of_nhds]
  exact T.metric _ (on_slice v C r hr hy) _ _

include hr in
theorem density (Y : MetricCoordinates D₂ N) (i : N → R.M)
    (hi : ContMDiff D₂ A ∞ i) (g : IsRiemannian D₂ (inducedField D₂ A i R.g))
    {y : Plane} (hy : y ∈ (B).Y) (hn : Y.source ∈ 𝓝 y)
    (he : i ∘ Y.toFun =ᶠ[𝓝 y] T.Y ∘ C.slice r.val) :
    Y.density (b₂) (inducedField D₂ A i R.g) y = C.inducedArea r.val y := by
  rw [g.chart_density (b₂) Y (mem_of_mem_nhds hn),Bel.Phase.Patch.inducedArea]
  congr 2
  ext a b
  rw [Chart.gram_apply,Matrix.of_apply]
  simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  exact form v T C r hr Y i hi hy hn he (Sobolev.axis a) (Sobolev.axis b)

end Parametrization

attribute [local instance] UnitPhase.leafCountable

include hr hu in
theorem integral_section {f : Model → ℝ≥0∞} (hf : Measurable f)
    (hs : Function.support f ⊆ T.K ∩ C.e.target) :
    (∫⁻ p, f (T.read p) ∂(H).sectionMeasure r.val v) =
      ∫⁻ y in (B).Y, ENNReal.ofReal (C.inducedArea r.val y) * f (C.slice r.val y) := by
  letI := ((H).embedded r v).charted
  letI := ((H).embedded r v).manifold
  let q := point P θ v r
  let e := (Z).coordinates q
  have he : e ∈ maximalAtlas D₂ ∞ ((H).sectionDomain r v) :=
    subset_maximalAtlas (show e ∈ atlas Plane ((H).sectionDomain r v) from ⟨Z,q,rfl⟩)
  let Y := MetricCoordinates.ofOpen e.symm
    ((contMDiffOn_symm_of_mem_maximalAtlas he).of_le (by simp))
    ((contMDiffOn_of_mem_maximalAtlas he).of_le (by simp))
  let G := inducedField D₂ A j R.g
  let g := (H).section_metric r v
  have hY : Y.source = (B).Y := target P θ v T C r hr hu
  have hsup : Function.support ((f ∘ T.read) ∘ j) ⊆ Y.target :=
    fun x hx => in_source P θ v T C r hr hu x (hs hx).1 (hs hx).2
  have hm := hf.comp T.measurable
  have hi := g.toSmoothMetric.lintegral_volumeMeasure (b₂) Y
    (hm.comp ((H).section_embedding r v).continuous.measurable) hsup
  erw [(H).lintegral_section r v hm]
  refine hi.trans ?_
  rw [hY]
  refine setLIntegral_congr_fun (B).openY.measurableSet fun y hy => ?_
  have hn : Y.source ∈ 𝓝 y := by rw [hY]; exact (B).openY.mem_nhds hy
  have hparam : j ∘ Y.toFun =ᶠ[𝓝 y] T.Y ∘ C.slice r.val :=
    ((B).openY.eventually_mem hy).mono fun _ hz => section_param P θ v T C r hr hu hz
  have hx : j (Y.toFun y) = T.Y (C.slice r.val y) := hparam.eq_of_nhds
  have hd : Y.density (b₂) G y = C.inducedArea r.val y :=
    density v T C r hr Y j ((H).section_smooth r v) g hy hn hparam
  change f (T.read (j (Y.toFun y))) * ENNReal.ofReal (Y.density (b₂) G y) = _
  rw [hd,hx,T.left _ (on_slice v C r hr hy),mul_comm]

end Curvature.Registration.UnitPhase.Face
