import Curvature.Geometry.FoliatedMetric.Product
import Curvature.Geometry.NormalFoliation.Block
import Curvature.Measure.ChartDensity.Induced

/-!
# The zero-shift metric on the product

For `st:geometry:normal-foliation` the joint smoothness assumptions
use every spatial chart. Values of the time-dependent data outside
the open interval have no geometric significance.
-/

open Filter Set Module Manifold IsManifold Bundle TopologicalSpace
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.NormalFoliation

open Atlas Chart

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {I : Opens ℝ}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

variable [FiniteDimensional ℝ E]

/-- Joint smoothness in each product chart. For the spatial family
the componentwise condition is equivalent by `Atlas.smooth_entries_iff`. -/
structure Data (I : Opens ℝ) (M : Type*) [TopologicalSpace M] [ChartedSpace E M] where
  interval : (I : Set ℝ).OrdConnected
  dimension : 1 ≤ finrank ℝ E
  n : ℝ × M → ℝ
  h : ℝ → BilinearField S M
  positive : ∀ t ∈ I, ∀ x, 0 < n (t,x)
  riemannian : ∀ t ∈ I, IsRiemannian S (h t)
  lapse : ∀ χ ∈ maximalAtlas S ∞ M, ContDiffOn ℝ ∞
    (fun z : ℝ × E => n (z.1,χ.symm z.2)) ((I : Set ℝ) ×ˢ χ.target)
  spatial : ∀ χ ∈ maximalAtlas S ∞ M, ContDiffOn ℝ ∞
    (fun z : ℝ × E => coefficients χ (h z.1) z.2) ((I : Set ℝ) ×ˢ χ.target)

namespace Data

variable (d : Data (E := E) I M) {χ : OpenPartialHomeomorph M E}

def lapseIn (χ : OpenPartialHomeomorph M E) (z : ℝ × E) := d.n (z.1,χ.symm z.2)
def spatialIn (χ : OpenPartialHomeomorph M E) (z : ℝ × E) := coefficients χ (d.h z.1) z.2

def metric : BilinearField A (I × M) := fun q =>
  let L := ContinuousLinearMap.fst ℝ ℝ (TangentSpace S q.2)
  let R := ContinuousLinearMap.snd ℝ ℝ (TangentSpace S q.2)
  (-(d.n (q.1,q.2))^2) • (L.smulRight L) +
    (R.precomp ℝ).comp ((d.h q.1 q.2).comp R)

theorem metric_apply (q : I × M) (u v : TangentSpace A q) :
    let a : ℝ × TangentSpace S q.2 := u
    let b : ℝ × TangentSpace S q.2 := v
    d.metric q u v = -(d.n (q.1,q.2))^2 * a.1 * b.1 + d.h q.1 q.2 a.2 b.2 := by
  intro a b
  rw [mul_assoc]
  rfl

theorem metric_symm (q : I × M) (u v : TangentSpace A q) :
    d.metric q u v = d.metric q v u := by
  rw [metric_apply,metric_apply]
  rw [(d.riemannian q.1 q.1.property).symm q.2, mul_right_comm]

theorem metric_injective (q : I × M) : Function.Injective (d.metric q) := by
  intro u v huv
  let a : ℝ × TangentSpace S q.2 := u
  let b : ℝ × TangentSpace S q.2 := v
  have ht := DFunLike.congr_fun huv (time E)
  erw [metric_apply,metric_apply] at ht
  change -(d.n (q.1,q.2))^2 * a.1 * 1 + d.h q.1 q.2 a.2 0 =
      -(d.n (q.1,q.2))^2 * b.1 * 1 + d.h q.1 q.2 b.2 0 at ht
  simp only [map_zero,add_zero,mul_one] at ht
  change a = b
  refine Prod.ext (mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2
    (d.positive q.1 q.1.property q.2).ne')) ht) ((d.riemannian q.1 q.1.property).nondegenerate q.2 ?_)
  ext w
  have h := DFunLike.congr_fun huv (0,w)
  erw [metric_apply,metric_apply] at h
  simpa only [mul_zero,zero_add] using h

theorem leaf_metric (t : I) :
    inducedField S A (fun x : M => (t,x)) d.metric = d.h t := by
  funext x
  ext u v
  rw [inducedField_apply,leaf_deriv,leaf_deriv,metric_apply]
  simp

variable [IsManifold 𝓘(ℝ,E) ∞ M]

omit [FiniteDimensional ℝ E] in
theorem box_inverse (t : I) (hχ : χ ∈ maximalAtlas S ∞ M)
    {q : I × M} (hq : q ∈ (box t χ).source) (v : ℝ × E) :
    (Atlas.differential (box_atlas t hχ) hq).symm v =
      (v.1, (Atlas.differential hχ hq.2).symm v.2) := by
  apply (Atlas.differential (box_atlas t hχ) hq).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,box_deriv t hχ]
  exact Prod.ext rfl (ContinuousLinearEquiv.apply_symm_apply _ _).symm

theorem box_formula (t : I) (hχ : χ ∈ maximalAtlas S ∞ M)
    {z : ℝ × E} (hz : z ∈ (box t χ).target) (u v : ℝ × E) :
    coefficients (box t χ) d.metric z u v =
      -(d.lapseIn χ z)^2 * u.1 * v.1 + d.spatialIn χ z u.2 v.2 := by
  obtain ⟨q,hq,rfl⟩ := (box t χ).surjOn hz
  rw [coefficients_apply (box_atlas t hχ) hq,box_inverse t hχ,box_inverse t hχ,metric_apply,box_apply]
  simp only [lapseIn,spatialIn,χ.left_inv hq.2,coefficients_apply hχ hq.2]

theorem box_smooth (t : I) (hχ : χ ∈ maximalAtlas S ∞ M) :
    ContDiffOn ℝ ∞ (coefficients (box t χ) d.metric) (box t χ).target := by
  apply (smooth_entries_iff (finBasis ℝ (ℝ × E))).mp
  intro i j
  have hn : ContDiffOn ℝ ∞ (d.lapseIn χ) (box t χ).target := by
    rw [box_target]
    exact d.lapse χ hχ
  have hh : ContDiffOn ℝ ∞ (d.spatialIn χ) (box t χ).target := by
    rw [box_target]
    exact d.spatial χ hχ
  let b := finBasis ℝ (ℝ × E)
  have he : ContDiffOn ℝ ∞ (fun z => -(d.lapseIn χ z)^2 * (b i).1 * (b j).1 +
      d.spatialIn χ z (b i).2 (b j).2) (box t χ).target :=
    ((((hn.pow 2).neg).mul contDiffOn_const).mul contDiffOn_const).add
      ((hh.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  exact he.congr fun _ hz => d.box_formula t hχ hz _ _

theorem smooth : SmoothMetric A d.metric := by
  refine smoothMetric_iff_entries.mpr ⟨d.metric_symm,d.metric_injective,?_⟩
  apply (smoothEntries_iff_preferred _).mpr
  intro q
  rw [← box_preferred q]
  exact (d.box_smooth q.1 (chart_mem_maximalAtlas q.2)).contDiffAt
    ((box q.1 (chartAt E q.2)).open_target.mem_nhds
      ((box q.1 (chartAt E q.2)).map_source (mem_chart_source (ℝ × E) q)))

theorem block (t : I) (hχ : χ ∈ maximalAtlas S ∞ M) :
    Block ((I : Set ℝ) ×ˢ χ.target) (d.lapseIn χ) (d.spatialIn χ)
      (coefficients (box t χ) d.metric) := by
  have ht := box_target t χ
  refine ⟨ht ▸ d.smooth.chart_metric (box_atlas t hχ), d.lapse χ hχ,
    fun z hz => d.positive _ hz.1 _, d.spatial χ hχ, ?_, ?_⟩
  · intro z hz v hv
    obtain ⟨x,hx,he⟩ := χ.surjOn hz.2
    rw [spatialIn,← he,coefficients_apply hχ hx]
    exact (d.riemannian z.1 hz.1).positive x _
      ((map_ne_zero_iff _ (Atlas.differential hχ hx).symm.injective).mpr hv)
  · exact fun _ hz => d.box_formula t hχ (ht.symm.subset hz)

end Data
end Curvature.NormalFoliation
