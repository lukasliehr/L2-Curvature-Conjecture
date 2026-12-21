import Curvature.Atoms.FaceMeasure.Section
import Curvature.Bel.Boundary.Integral
import Curvature.Connection.Setting.Scalar
import Curvature.Measure.Divergence.Integral

/-!
# Local slicing of a null face by its clock

Lemma 105.1 (`st:fb156-1:face-measure`). The restriction of an adapted
chart is in the constructed atlas of each level it meets. Its Riemannian
density agrees with the area factor in the boundary formula.
-/

open Filter MeasureTheory Set Module IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms.NullFace
open Bel.Boundary

local notation "A" => 𝓡∂ 3
local notation "S" => 𝓘(ℝ,Plane)
local notation "R" => 𝓘(ℝ,ℝ)

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} {g : BilinearField J N} {t : N → ℝ} {a b : ℝ}
    {j : M → N} (h : NullFace J g t a b j)
    [IsManifold (𝓡∂ 3) ∞ M] [IsManifold J ∞ N]
    {p : M} (C : Adapted A p (t ∘ j)) {s : ℝ}

local notation "P" => Section (t ∘ j) s
local notation "ι" => (Subtype.val : P → M)

include h

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem slicing : Slicing A g h.L (fun p => normal J g t (j p)) (t ∘ j) (lapse J g t ∘ j) := by
  refine ⟨h.smooth_time,
    (h.metric.toSmoothMetric.smooth_lapse h.clock h.timelike).mdifferentiable.continuous.comp
      h.smooth.continuous, fun _ => lapse_pos (h.timelike _), fun p => (h.nullVector p).2,
    fun _ => normal_unit (h.timelike _), fun p => (h.metric.symm _ _ _).trans (h.pairing p), ?_⟩
  intro q v
  have he : mvfderiv A (t ∘ j) q v =
      mvfderiv J t (j q) (mfderiv A J j q v) :=
    mfderiv_comp_apply q (h.clock.mdifferentiable _) (h.smooth.mdifferentiable (by simp) _) _
  rw [he, normal, map_smul (g _), smul_apply, smul_eq_mul, h.metric.toSmoothMetric.gradient_pairing]
  rfl

theorem section_coefficients (D : SectionChart (t ∘ j) s) (q : P) {y : Plane} (hy : y ∈ D.Y) :
    letI := (h.charts s).charted
    Atlas.coefficients (D.chart q) (inducedField S J (j ∘ ι) g) y =
      inducedField S A D.param (inducedField A J j g) y := by
  letI := (h.charts s).charted
  letI := (h.charts s).manifold
  have hi := (h.charts s).smooth.mdifferentiable (by simp)
  have he : inducedField S J (j ∘ ι) g = inducedField S A ι (inducedField A J j g) := by
    funext x
    ext u v
    rw [inducedField_apply, inducedField_apply, inducedField_apply,
      mfderiv_comp x (h.smooth.mdifferentiable (by simp) _) (hi x)]
    rfl
  rw [he]
  let e := D.chart q
  have hh : ι ∘ e.symm =ᶠ[𝓝 y] D.param :=
    (D.openY.eventually_mem hy).mono fun _ hz => D.inverse_apply q hz
  have hs := (contMDiffAt_symm_of_mem_maximalAtlas
    ((h.charts s).chart_mem D q) hy).mdifferentiableAt (by simp)
  have hd := hh.mfderiv_eq (I := S) (I' := A)
  rw [mfderiv_comp y (hi _) hs] at hd
  have hv (u : Plane) :
      mfderiv S A ι (e.symm y) (mfderiv S S e.symm y u) = mfderiv S A D.param y u :=
    DFunLike.congr_fun hd u
  have hy' : ι (e.symm y) = D.param y := hh.eq_of_nhds
  ext u v
  change inducedField A J j g (ι (e.symm y))
      (mfderiv S A ι (e.symm y) (mfderiv S S e.symm y u))
      (mfderiv S A ι (e.symm y) (mfderiv S S e.symm y v)) = _
  erw [hv, hv, hy']
  rfl

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The area measure pushed into the face. -/
def slice (s : ℝ) : Measure M :=
  (h.area s).map (Subtype.val : Section (t ∘ j) s → M)

theorem slice_integral (s : ℝ) {f : M → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, f q ∂h.slice s) = ∫⁻ q, f q.val ∂h.area s :=
  lintegral_map hf measurable_subtype_coe

theorem local_section (hs : s ∈ Ioo C.a C.b) {f : M → ℝ≥0∞} (hf : Measurable f)
    (hu : Function.support f ⊆ C.e.source) :
    (∫⁻ q, f q ∂h.slice s) =
      ∫⁻ y in C.Y, f (C.e.symm (s,y)) * ENNReal.ofReal (Bel.Boundary.area g j C (s,y)) := by
  letI := (h.charts s).charted
  letI := (h.charts s).manifold
  letI : SecondCountableTopology P := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let D := SectionChart.ofAdapted C hs
  have hy : (C.e p).2 ∈ C.Y := ((Bel.LevelCoordinate.Chart.target C).le (C.e.map_source C.mem)).2
  let q : P := ⟨C.param s (C.e p).2, C.level hs hy⟩
  have hD := (h.charts s).chart_mem D q
  let Y := MetricCoordinates.fromAtlas hD
  have hv : Function.support (f ∘ ι) ⊆ Y.target := fun _ hz => hu hz
  rw [h.slice_integral s hf]
  refine ((h.section_metric s).toSmoothMetric.lintegral_volumeMeasure
    planeBasis Y (hf.comp measurable_subtype_coe) hv).trans ?_
  refine setLIntegral_congr_fun C.openY.measurableSet fun y hy => ?_
  have hd : Y.density planeBasis (inducedField S J (j ∘ ι) g) y = Bel.Boundary.area g j C (s,y) := by
    rw [MetricCoordinates.density, MetricCoordinates.fromAtlas_form hD _ (show y ∈ D.Y from hy),
      h.section_coefficients D q hy]
    exact h.slicing.leaf_area h.surface C hs hy
  exact congrArg₂ (· * ·) (congrArg f (D.inverse_apply q hy)) (congrArg ENNReal.ofReal hd)

end Curvature.Atoms.NullFace
