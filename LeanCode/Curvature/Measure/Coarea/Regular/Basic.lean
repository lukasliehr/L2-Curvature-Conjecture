import Curvature.Measure.Coarea.FoliationChart
import Curvature.Measure.Coarea.Temporal.Density
import Curvature.Initial.LocalLevels.Basic

/-!
# Regular level functions in all dimensions at least two

Definition 30.13 (`st:coarea:level-setting`). Smoothness and
nonvanishing of the differential are local on the given open set.
The free coordinate space has dimension one less than the ambient
model. No first point of the manifold or of a level is required.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Manifold Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Coarea

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I" => 𝓘(ℝ,E)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

structure RegularLevel (g : BilinearField I M) (U : Set M) (u : M → ℝ) : Prop where
  dimension : 2 ≤ finrank ℝ E
  metric : IsRiemannian I g
  open_set : IsOpen U
  smooth : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ u U
  regular : ∀ p ∈ U, mvfderiv I u p ≠ 0

namespace RegularLevel

variable {g : BilinearField 𝓘(ℝ,E) M} {U : Set M} {u : M → ℝ}
    (h : RegularLevel g U u)

/-- The open set is retained even when u has an ambient representative. -/
abbrev level (U : Set M) (u : M → ℝ) (s : ℝ) := {x | x ∈ U ∧ u x = s}

abbrev Free (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  EuclideanSpace ℝ (Fin (finrank ℝ E - 1))

local notation "V" => Free E
local notation "J" => 𝓘(ℝ,Free E)

def frame (h : RegularLevel g U u) : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × Free E) := by
  have he : finrank ℝ (WithLp 2 (ℝ × V)) = finrank ℝ E := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × V)).finrank_eq,finrank_prod,
      finrank_self,finrank_euclideanSpace_fin]
    have := h.dimension
    omega
  exact (stdOrthonormalBasis ℝ E).repr.trans
    ((stdOrthonormalBasis ℝ (WithLp 2 (ℝ × V))).reindex (finCongr he)).repr.symm

abbrev split (h : RegularLevel g U u) := TemporalChart.split h.frame

abbrev Folio (h : RegularLevel g U u) := AdaptedChart U u h.split

/-- The inverse length of the Riemannian gradient, with the same
definition as for the three-dimensional incoming level data. -/
abbrev lapse (_h : RegularLevel g U u) := Initial.LocalLevels.lapse g u

variable {p : M}
include h

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem free_dim : finrank ℝ V + 1 = finrank ℝ E := by
  rw [finrank_euclideanSpace_fin]
  have := h.dimension
  omega

theorem gradient_ne (hp : p ∈ U) : gradient I g u p ≠ 0 := by
  intro hn
  apply h.regular p hp
  ext v
  rw [← h.metric.gradient_pairing,hn,map_zero]

theorem positive (hp : p ∈ U) :
    0 < g p (gradient I g u p) (gradient I g u p) :=
  h.metric.positive p _ (h.gradient_ne hp)

theorem lapse_pos (hp : p ∈ U) : 0 < h.lapse p :=
  inv_pos.mpr (Real.sqrt_pos.mpr (h.positive hp))

theorem smooth_lapse : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ h.lapse U := by
  have hc : ContDiffOn ℝ ∞ (fun t => (Real.sqrt t)⁻¹) (Ioi 0) :=
    isOpen_Ioi.contDiffOn_iff.mpr fun _ ht =>
      (Real.contDiffAt_sqrt (ne_of_gt ht)).inv (Real.sqrt_pos.mpr ht).ne'
  have hg := Optical.smooth_gradient h.metric.toSmoothMetric h.open_set h.smooth
  exact hc.contMDiffOn.comp
    (Optical.smooth_pair h.metric.toSmoothMetric h.open_set hg hg)
    (fun _ hp => h.positive hp)

theorem surjective (hp : p ∈ U) : Function.Surjective (mvfderiv I u p) := by
  intro r
  let v := gradient I g u p
  refine ⟨(r / g p v v) • v,?_⟩
  rw [map_smul,smul_eq_mul,← h.metric.gradient_pairing]
  exact div_mul_cancel₀ _ (h.positive hp).ne'

theorem adapted (hp : p ∈ U) :
    ∃ X : h.Folio, p ∈ X.chart.source :=
  adapted_chart h.split h.open_set hp h.smooth (h.surjective hp)

theorem embedded (s : ℝ) : IsEmbeddedSlice («V» := E) ℝ V (level U u s) :=
  embedded_level h.split (by have := h.free_dim; have := h.dimension; omega)
    h.open_set h.smooth (fun _ hp => h.surjective hp) s

theorem induced (s : ℝ) :
    letI := (h.embedded s).charted
    IsRiemannian J (inducedField J I (Subtype.val : level U u s → M) g) :=
  (h.embedded s).smooth_metric_of_positive h.metric

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

def area (h : RegularLevel g U u) (s : ℝ) : Measure (level U u s) :=
  letI := (h.embedded s).charted
  letI := (h.embedded s).manifold
  (h.induced s).toSmoothMetric.volumeMeasure
    (EuclideanSpace.basisFun (Fin (finrank ℝ E - 1)) ℝ)

theorem area_empty (s : ℝ) [IsEmpty (level U u s)] : h.area s = 0 := by
  ext A _
  rw [Set.eq_empty_of_isEmpty A,measure_empty,measure_empty]

theorem area_properties (s : ℝ) :
    IsLocallyFiniteMeasure (h.area s) ∧ (∀ K, IsCompact K → h.area s K < ⊤) ∧
    SigmaFinite (h.area s) := by
  letI := (h.embedded s).charted
  letI := (h.embedded s).manifold
  exact (h.induced s).toSmoothMetric.volumeMeasure_properties _

end RegularLevel
end Curvature.Coarea
