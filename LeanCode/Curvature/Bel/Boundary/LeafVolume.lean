import Curvature.Bel.Boundary.Integral

/-!
# Identification of the slice measure with Riemannian area

In `st:bel:boundary` (c), give the spatial parameter domain its
induced metric. The area measure used in the iterated integral is
the image of its Riemannian measure under the smooth inclusion of
the slice into the hypersurface.
-/

open Filter MeasureTheory Set Module IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Bel.Boundary

local notation "P" => 𝓘(ℝ,Plane)
variable {F H K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {j : M → N} {g : BilinearField J N}
    [FiniteDimensional ℝ F] [IsManifold J ∞ N] {W T V : Along J j}
    {t n : M → ℝ} {p : M}

namespace Adapted

variable (C : Adapted I p t) {r : ℝ}

def labels : Opens Plane := ⟨C.Y,C.openY⟩

def slice (r : ℝ) (y : C.labels) : M := C.param r y.val

theorem slice_smooth (hr : r ∈ Ioo C.a C.b) : ContMDiff P I ∞ (C.slice r) :=
  (C.param_smooth hr).comp_contMDiff contMDiff_subtype_val fun y => y.property

theorem slice_embedding (hr : r ∈ Ioo C.a C.b) : Topology.IsEmbedding (C.slice r) :=
  C.embedding hr

def labelBase : C.labels := ⟨(C.e p).2,((LevelCoordinate.Chart.target C).le (C.e.map_source C.mem)).2⟩

def labelChart : MetricCoordinates P C.labels := MetricCoordinates.preferred P C.labelBase

theorem label_target : C.labelChart.target = univ := by
  change (extChartAt P C.labelBase).source = _
  rw [extChartAt_source,Opens.chartAt_eq]
  simp [mfld_simps]

theorem label_source : C.labelChart.source = C.Y := by
  change (extChartAt P C.labelBase).target = (C.labels : Set Plane)
  rw [extChartAt_target,Opens.chartAt_eq,OpenPartialHomeomorph.subtypeRestr_def]
  simp [mfld_simps]

theorem label_coord (q : C.labels) (v : Plane) :
    C.labelChart.coordD q v = v := by
  change mfderiv P P (extChartAt P q) q v = v
  rw [mfderiv_extChartAt_self]
  rfl

theorem slice_deriv (hr : r ∈ Ioo C.a C.b) (q : C.labels) (v : Plane) :
    mfderiv P I (C.slice r) q v = mfderiv P I (C.param r) q.val v := by
  have hd := ((C.param_smooth hr).contMDiffAt
    (C.openY.mem_nhds q.property)).mdifferentiableAt (by simp)
  have he : mfderiv P P (Subtype.val : C.labels → Plane) q v = v := C.label_coord q v
  have hi : MDifferentiableAt P P (Subtype.val : C.labels → Plane) q :=
    (contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _
  exact (mfderiv_comp_apply q hd hi v).trans
    (congrArg (fun w : Plane => mfderiv P I (C.param r) q.val w) he)

end Adapted

namespace Slicing

variable (σ : Slicing I g W T t n) (h : Surface I J g j W)
    (C : Adapted I p t) {r : ℝ} (hr : r ∈ Ioo C.a C.b)

include h hr

theorem slice_pullback (q : C.labels) (u v : Plane) :
    inducedField P J (j ∘ C.slice r) g q u v =
      inducedField P I (C.param r) (inducedField I J j g) q.val u v := by
  have hd := h.smooth.mdifferentiable (by simp) (C.slice r q)
  have hc := (C.slice_smooth hr).mdifferentiable (by simp) q
  have he (w : Plane) : mfderiv P J (j ∘ C.slice r) q w =
      mfderiv I J j (C.slice r q) (mfderiv P I (C.param r) q.val w) :=
    (mfderiv_comp_apply q hd hc w).trans
      (congrArg (mfderiv I J j (C.slice r q)) (C.slice_deriv hr q w))
  exact congrArg₂ (fun v w => g (j (C.slice r q)) v w) (he u) (he v)

include σ

theorem leaf_metric : IsRiemannian P (inducedField P J (j ∘ C.slice r) g) := by
  have hp (q : C.labels) (u : TangentSpace P q) (hu : u ≠ 0) :
      0 < inducedField P J (j ∘ C.slice r) g q u u :=
    (σ.leaf_positive h C hr q.property _ hu).trans_eq (slice_pullback h C hr q u u).symm
  have hj := h.smooth.comp (C.slice_smooth hr)
  refine ⟨smooth_inducedField h.lorentz.toSmoothMetric (hj.mdifferentiable (by simp))
    (chartExtensions_of_smooth hj) ?_,hp⟩
  intro q u v he
  by_contra hn
  have hh := hp q (u-v) (sub_ne_zero.mpr hn)
  rw [map_sub (inducedField P J (j ∘ C.slice r) g q),he,sub_self,zero_apply] at hh
  exact hh.false

theorem leaf_density (q : C.labels) :
    C.labelChart.density planeBasis (inducedField P J (j ∘ C.slice r) g) q.val =
      area g j C (r,q.val) := by
  have hq : q ∈ C.labelChart.target := C.label_target.ge trivial
  have he : C.labelChart.form (inducedField P J (j ∘ C.slice r) g) q.val =
      inducedField P I (C.param r) (inducedField I J j g) q.val := by
    ext u v
    have hh := C.labelChart.form_coordD (inducedField P J (j ∘ C.slice r) g) hq u v
    rw [C.label_coord,C.label_coord] at hh
    exact hh.trans (slice_pullback h C hr q u v)
  rw [MetricCoordinates.density,he]
  exact σ.leaf_area h C hr q.property

variable [MeasurableSpace M] [BorelSpace M]

theorem slice_measure (hv : Normalized g W V) :
    sliceArea C.e.symm C.Y (area g j C) r =
      ((σ.leaf_metric h C hr).toSmoothMetric.volumeMeasure planeBasis).map (C.slice r) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hm := (C.slice_smooth hr).continuous.measurable
  have hm' : Measurable (fun y => f (C.slice r y)) := hf.comp hm
  rw [lintegral_map hf hm,slice_integral C.openY C.continuous (σ.area_continuous h C hv) hr hf,
    (σ.leaf_metric h C hr).toSmoothMetric.lintegral_volumeMeasure planeBasis C.labelChart
      hm' (by rw [C.label_target]; exact subset_univ _),C.label_source]
  apply setLIntegral_congr_fun C.openY.measurableSet
  intro y hy
  let q : C.labels := ⟨y,hy⟩
  have he : C.labelChart.toFun y = q := C.labelChart.right_inv' (C.label_target.ge (mem_univ q))
  dsimp only [Function.comp_apply]
  rw [he,σ.leaf_density h C hr q]
  rfl

end Slicing
end Curvature.Bel.Boundary
