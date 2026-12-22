import Curvature.Optical.Cylinder.Section
import Curvature.Geometry.Gram

/-!
# Regularity of the section frame and area density

Use a local ambient representative in the parametrizing coordinates,
including the time endpoints. No global bound on the metric is used.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.Cylinder.Data

open Sharp (X)
open Sobolev (axis)
open Coarea (ExtendsAt)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ} (A : Data I g t u s u₀)
    {z : Base}

local notation "D" => domain s
local notation "R" => A.metric.toSmoothMetric.representative

set_option backward.isDefEq.respectTransparency false

def columns (a : M) (y : Base) :=
  (fderivWithin ℝ (A.patch a) D y).comp (ContinuousLinearMap.inr ℝ ℝ X)

theorem columns_ext (hz : z ∈ D) {a : M} (ha : A.Φ z ∈ (extChartAt I a).source) :
    ExtendsAt ∞ D z (A.columns a) :=
  ((A.extension z hz a ha).derivative (ClosedData.unique A.time.1)).smooth_comp
    (u := fun f : Base →L[ℝ] E => f.comp (ContinuousLinearMap.inr ℝ ℝ X)) hz
      (contDiff_id.clm_comp contDiff_const)

theorem columns_apply (hz : z ∈ D) {a : M} (ha : A.Φ z ∈ (extChartAt I a).source) (x : X) :
    A.columns a z x = chartD I a (A.Φ z) (A.lift z x) :=
  A.patch_deriv hz ha (0,x)

theorem γ_ext (hz : z ∈ D) : ExtendsAt ∞ D z A.γ := by
  obtain ⟨U,hU⟩ := A.metric.toSmoothMetric.representative_spec (A.Φ z)
  have he := (A.extension z hz _ hU.source).postcomp hz hU.metric.isOpen hU.mem hU.metric.smooth
  have hc := A.columns_ext hz hU.source
  have h := he.bilinearComp hc hc hz
  refine Coarea.ExtendsAt.germ_iff.mpr ((Coarea.ExtendsAt.germ_iff.mp h).congr ?_)
  have hs : ∀ᶠ y in 𝓝[D] z, A.Φ y ∈ (extChartAt I (A.Φ z)).source :=
    (A.smooth.continuousOn z hz).eventually (extChartAt_source_mem_nhds (I := I) _)
  filter_upwards [self_mem_nhdsWithin,hs,A.patch_pair hz] with y hy ha hb
  ext v w
  change R (A.Φ z) (A.patch (A.Φ z) y) (A.columns (A.Φ z) y v) (A.columns (A.Φ z) y w) = _
  rw [A.columns_apply hy ha,A.columns_apply hy ha,hb]
  rfl

theorem γ_smooth : ContDiffOn ℝ ∞ A.γ D := fun _ hz => (A.γ_ext hz).regular hz

theorem det_pos (hz : z ∈ D) : 0 < (Chart.gram (A.γ z) Sharp.Frame.basis).det :=
  gram_det_positive _ (A.γ z).toBilinForm (A.γ_symm z) (A.γ_pos hz)

theorem J_pos (hz : z ∈ D) : 0 < A.J z := Real.sqrt_pos.mpr (A.det_pos hz)

theorem J_smooth : ContDiffOn ℝ ∞ A.J D := by
  have he (v w : X) : ContDiffOn ℝ ∞ (fun z => A.γ z v w) D :=
    (A.γ_smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  apply ContDiffOn.sqrt _ (fun z hz => (A.det_pos hz).ne')
  simp only [Matrix.det_fin_two,Chart.gram_apply]
  exact ((he _ _).mul (he _ _)).sub ((he _ _).mul (he _ _))

theorem axes_smooth (i : Fin 2) : ContDiffOn ℝ ∞ (fun y => A.axes y i) D := by
  let x := axis (0 : Fin 2)
  let y := axis (1 : Fin 2)
  let a := fun z => (√(A.γ z x x))⁻¹ • x
  let w := fun z => y - A.γ z y (a z) • a z
  have hx : x ≠ 0 := by
    intro he
    have hc := congrArg (fun v : X => v 0) he
    simp [x,axis] at hc
  have hw (z) : w z ≠ 0 := by
    intro he
    have hc := congrArg (fun v : X => v 1) he
    simp [w,a,x,y,axis] at hc
  have norm {f : Base → X} (hf : ContDiffOn ℝ ∞ f D) (hn : ∀ z, f z ≠ 0) :
      ContDiffOn ℝ ∞ (fun z => (√(A.γ z (f z) (f z)))⁻¹ • f z) D := by
    have hp (z) (hz : z ∈ D) := A.γ_pos hz _ (hn z)
    exact ((((A.γ_smooth.clm_apply hf).clm_apply hf).sqrt (fun z hz => (hp z hz).ne')).inv
      (fun z hz => (Real.sqrt_pos.mpr (hp z hz)).ne')).smul hf
  have ha : ContDiffOn ℝ ∞ a D := norm contDiffOn_const (fun _ => hx)
  have hd : ContDiffOn ℝ ∞ w D :=
    contDiffOn_const.sub (((A.γ_smooth.clm_apply contDiffOn_const).clm_apply ha).smul ha)
  fin_cases i
  · exact ha
  · exact norm hd hw

theorem J_section {r : ℝ} (hr : r ∈ Icc 0 s) :
    ContDiff ℝ ∞ (fun x => A.J (r,x)) :=
  A.J_smooth.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ => ⟨hr,trivial⟩

theorem axes_section {r : ℝ} (hr : r ∈ Icc 0 s) (i : Fin 2) :
    ContDiff ℝ ∞ (fun x => A.axes (r,x) i) :=
  (A.axes_smooth i).comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ => ⟨hr,trivial⟩

end Curvature.Optical.Cylinder.Data
