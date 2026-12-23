import Curvature.Geometry.GlobalChart
import Curvature.Measure.CoordinateDensity.Cartesian
import Curvature.Measure.SliceBounds
import Curvature.Optical.Lapse.Data
import Curvature.Optical.Lapse.Leaf.Regular

/-!
# Leaf norms of a framed normal product

For `st:fd109-1:lapse-leaf`. The coordinate density is the metric volume of the leaf, and each
leaf norm is at most the essential supremum in time, on every leaf and at the caps too. For the
provisional data the Cartesian coordinates are a comparable global chart, and the leaf norms are
at most the size.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint ChartSpace)
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable)

local notation "S" => 𝓘(ℝ,X)

/-- The identity as a global chart of a leaf. -/
def cartesian : Diffeomorph S S X X ∞ := Diffeomorph.refl S X ∞

theorem cartesian_metric (g : BilinearField S X) : GlobalChart.metric g cartesian = g := by
  funext x
  have h : mfderiv S S (id : X → X) x = ContinuousLinearMap.id ℝ X := mfderiv_id
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  change g x (mfderiv S S (id : X → X) x u) (mfderiv S S (id : X → X) x v) = g x u v
  rw [h]
  rfl

namespace Framed

variable {s : ℝ} (B : Framed s) {t : ℝ} {ι : Type*} [Fintype ι]
    {U : ι → ChartPoint → ℝ} {p : ℝ}

/-- The metric of a leaf. -/
def leafMetric (t : ℝ) : BilinearField S X := B.product.h t

theorem leaf_riemannian (ht : t ∈ Icc 0 s) : IsRiemannian S (B.leafMetric t) :=
  B.product.riemannian t ht

theorem density_eq (t : ℝ) (x : X) :
    B.density (t,x) = CoordinateDensity.density (d := 3) (B.leafMetric t) x := by
  rw [Fields.density,CoordinateDensity.density]
  congr 2

/-- The leaf measure of the data is the metric volume. -/
theorem leaf_volume (ht : t ∈ Icc 0 s) : B.leaf t = volumeMeasure (B.leaf_riemannian ht) := by
  refine Eq.trans ?_ (CoordinateDensity.volume_eq (d := 3) (B.leaf_riemannian ht)).symm
  rw [Fields.leaf]
  congr 1

theorem density_continuous : ContinuousOn B.density (slab s) := by
  refine ContinuousOn.sqrt ?_
  simp only [Matrix.det_apply']
  refine continuousOn_finsetSum _ fun _ _ => continuousOn_const.mul
    (continuousOn_finsetProd _ fun i _ => ?_)
  exact ((regular B.smooth_g).continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const

/-- The norm on one leaf of a finite array. -/
def leafNorm (t : ℝ) (p : ℝ≥0∞) (U : ι → ChartPoint → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => √(∑ i, U i (t,x) ^ 2)) p (B.leaf t)

/-- A leaf norm is at most the essential supremum over the leaves, at the caps too. -/
theorem leaf_bound (hU : ∀ i, ContinuousOn (U i) (slab s)) (hp : 1 ≤ p) (ht : t ∈ Icc 0 s) :
    B.leafNorm t (ENNReal.ofReal p) U ≤ B.mixed ⊤ (ENNReal.ofReal p) U := by
  have hf : ContinuousOn (fun z : ChartPoint => √(∑ i, U i z ^ 2)) (slab s) :=
    (continuousOn_finsetSum _ fun i _ => (hU i).pow 2).sqrt
  have h := (SliceBounds.slice_bounds_on B.length B.density_continuous hf hp).2
  have h₁ : B.leafNorm t (ENNReal.ofReal p) U ≤
      ⨆ r ∈ Icc 0 s, SliceBounds.size B.density (fun z => √(∑ i, U i z ^ 2)) p r :=
    le_iSup₂_of_le t ht le_rfl
  rw [h] at h₁
  refine h₁.trans (le_of_eq ?_)
  rw [Fields.mixed,eLpNorm_exponent_top,← restrict_Ioo_eq_restrict_Icc]
  rfl

theorem spatial_smooth (i : Fin 3 × Fin 4 × Fin 4) : ContDiffOn ℝ ∞ (B.spatial i) (slab s) :=
  B.A_smooth _ _ _

theorem temporal_smooth (i : Fin 4 × Fin 4) : ContDiffOn ℝ ∞ (B.temporal i) (slab s) :=
  B.A_smooth _ _ _

/-- Bounds of the curvature and of the spatial connection on one leaf whose metric is comparable
with the Euclidean one. -/
structure LeafBound (Λ η t : ℝ) : Prop where
  time : t ∈ Icc 0 s
  one : 1 ≤ Λ
  nonneg : 0 ≤ η
  comparable : Comparable (B.leafMetric t) Λ
  curvature : B.leafNorm t 2 B.R ≤ ENNReal.ofReal η
  spatial : B.leafNorm t 2 B.spatial ≤ ENNReal.ofReal η
  d_spatial : B.leafNorm t 2 (B.d B.spatial) ≤ ENNReal.ofReal η

theorem LeafBound.chart {Λ η : ℝ} (H : B.LeafBound Λ η t) :
    Comparable (GlobalChart.metric (B.leafMetric t) cartesian) Λ :=
  (cartesian_metric (B.leafMetric t)).symm ▸ H.comparable

end Framed

namespace Data

variable {s Λ η : ℝ} (B : Data s Λ η) {t : ℝ}

/-- The leaves of the data are maximal, at the caps too. -/
theorem product_maximal : B.product.Maximal := B.toFramed.product_maximal B.maximal

/-- The normal product of the data is a vacuum. -/
theorem product_vacuum : B.product.Vacuum := B.toFramed.product_vacuum B.vacuum

theorem leaf_comparable (ht : t ∈ Icc 0 s) : Comparable (B.leafMetric t) Λ :=
  fun x v => B.comparison (t,x) ⟨ht,mem_univ _⟩ v

theorem chart_comparable (ht : t ∈ Icc 0 s) :
    Comparable (GlobalChart.metric (B.leafMetric t) cartesian) Λ :=
  (cartesian_metric (B.leafMetric t)).symm ▸ B.leaf_comparable ht

/-- Each leaf norm under an `L^∞_t` norm in the size of the data is at most `η`. -/
structure LeafInputs (t : ℝ) : Prop where
  curvature : B.leafNorm t 2 B.R ≤ ENNReal.ofReal η
  spatial : B.leafNorm t 2 B.spatial ≤ ENNReal.ofReal η
  d_spatial : B.leafNorm t 2 (B.d B.spatial) ≤ ENNReal.ofReal η
  temporal : B.leafNorm t 4 B.temporal ≤ ENNReal.ofReal η
  d_temporal : B.leafNorm t 2 (B.d B.temporal) ≤ ENNReal.ofReal η
  d_temporal_three : B.leafNorm t 3 (B.d B.temporal) ≤ ENNReal.ofReal η
  dd_temporal : B.leafNorm t (3/2) (B.d (B.d B.temporal)) ≤ ENNReal.ofReal η

theorem leaf_inputs (ht : t ∈ Icc 0 s) : B.LeafInputs t := by
  have hs (i) := (B.spatial_smooth i).continuousOn
  have hT := B.temporal_smooth
  have hdT := B.d_smooth hT
  have hb := B.bound
  rw [Fields.size] at hb
  have h₂ : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have h₃ : ENNReal.ofReal 3 = 3 := ENNReal.ofReal_ofNat 3
  have h₄ : ENNReal.ofReal 4 = 4 := ENNReal.ofReal_ofNat 4
  have h₅ : ENNReal.ofReal (3/2) = 3/2 := by
    rw [ENNReal.ofReal_div_of_pos two_pos,h₂,h₃]
  have b₁ := B.leaf_bound (fun i => (B.R_smooth i).continuousOn) (p := 2) (by norm_num) ht
  have b₂ := B.leaf_bound hs (p := 2) (by norm_num) ht
  have b₃ := B.leaf_bound (fun i => (B.d_smooth B.spatial_smooth i).continuousOn) (p := 2)
    (by norm_num) ht
  have b₄ := B.leaf_bound (fun i => (hT i).continuousOn) (p := 4) (by norm_num) ht
  have b₅ := B.leaf_bound (fun i => (hdT i).continuousOn) (p := 2) (by norm_num) ht
  have b₆ := B.leaf_bound (fun i => (hdT i).continuousOn) (p := 3) (by norm_num) ht
  have b₇ := B.leaf_bound (fun i => (B.d_smooth hdT i).continuousOn) (p := 3/2) (by norm_num) ht
  rw [h₂] at b₁ b₂ b₃ b₅
  rw [h₄] at b₄
  rw [h₃] at b₆
  rw [h₅] at b₇
  have c₇ := (le_self_add.trans le_self_add).trans hb
  have c₆ := le_self_add.trans c₇
  have c₅ := le_self_add.trans c₆
  have c₄ := le_self_add.trans c₅
  have c₃ := le_self_add.trans c₄
  have c₂ := le_self_add.trans c₃
  exact ⟨b₁.trans (le_self_add.trans c₂),b₂.trans (le_add_self.trans c₂),
    b₃.trans (le_add_self.trans c₃),b₄.trans (le_add_self.trans c₄),
    b₅.trans (le_add_self.trans c₅),b₆.trans (le_add_self.trans c₆),
    b₇.trans (le_add_self.trans c₇)⟩

/-- The bounds of the data on one leaf. -/
theorem leaf_bounds (ht : t ∈ Icc 0 s) : B.LeafBound Λ η t :=
  have h := B.leaf_inputs ht
  ⟨ht,B.one,B.range.1,B.leaf_comparable ht,h.curvature,h.spatial,h.d_spatial⟩

end Data
end Curvature.Optical.Lapse
