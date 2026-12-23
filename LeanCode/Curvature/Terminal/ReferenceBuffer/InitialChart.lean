import Curvature.Coulomb.InitialFrame.ReferenceInitial
import Curvature.Terminal.FermiWindow
import Curvature.Terminal.PreparedDatum
import Curvature.Terminal.ReferenceBuffer.Supply

/-!
# The initial normal chart of a coefficient record

Step 1 of the proof of Theorem `st:a20-reference-buffer:main`. A coefficient record on `[0,a]` of a
development of a datum gives a vacuum normal chart. Its data at time zero are the datum in the
coordinates x and its lapse tends to one at infinity. If the weighted size of the datum is at most
`δ_i`, the datum satisfies the hypotheses of Corollary `st:coulomb:initial`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.ReferenceBuffer

open Connection.Temporal (VacuumChart shapeTrace)
open Coulomb (components₂ formField)
open Coulomb.Canonical (AllBounded AllSobolev)
open Coulomb.Initial (leafGram leafSecond startTime)
open Coulomb.InitialFrame (SmallDatum chartSecond chartSize initialFrame)
open Harmonic (X)
open Sobolev (axis classicalGradient)
open Temporal (Leaf)

local notation "S₃" => 𝓘(ℝ,X)

universe v

/-- The trace of the second form of a leaf in the entries. -/
theorem shape_trace {J : Time.Domain} (P : SlabMetric J) (r : J) (x : X) :
    shapeTrace P (r.val,x) =
      Coulomb.traceForm (Coulomb.Leaf.riemannian P r) (Coulomb.Leaf.k P r) x := by
  rw [Coulomb.traceForm_refl]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Coulomb.entry_refl,smul_eq_mul,Coulomb.Initial.leaf_matrix]
  exact congrArg _ (Coulomb.Initial.leaf_second P r x _ _).symm

/-- The Cartesian matrix of a metric is the array of its components. -/
theorem matrix_components (g : BilinearField 𝓘(ℝ,X) X) :
    CoordinateDensity.matrix g = Terminal.components g := by
  funext x
  ext i j
  exact CoordinateDensity.matrix_apply _ x i j

variable {D : MaximalData.{v}} {Λ₀ : ℝ} {C : InitialCoordinates D Λ₀} {E L M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace L]
    [TopologicalSpace M] [ChartedSpace L M] {I : ModelWithCorners ℝ E L} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {J : Time.Forward} {h : BilinearField I M} {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J.toDomain t s)]
    {d : Development D I J h t ι F} {a : ℝ} {c : WindowConstants}

section Fields

omit [MeasurableSpace M] [BorelSpace M]

variable (C) (d) in
/-- The second form of the initial leaf in the coordinates x is that of the datum. -/
theorem initial_second : LowReference.chartSecond d C.x 0 = C.k :=
  congrArg (inducedField S₃ S₃ C.x.symm) d.initial_second

variable (C) (d) in
include d in
/-- The lapse of a development tends to one at infinity on every leaf. -/
theorem lapse_infinity (s : J) :
    Tendsto (LowReference.chartLapse I h t F C.x s) (cocompact X) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K,hK,h₁⟩ := d.asymptotic s ε hε
  let e := C.leafMap d s
  filter_upwards [(e.toHomeomorph.isCompact_preimage.mpr hK).compl_mem_cocompact] with z hz
  exact h₁ (e z) hz

end Fields

variable (W : CoefficientWindow C d 0 a c)

/-- The vacuum normal chart of a coefficient record that starts at time zero. -/
def recordChart : VacuumChart where
  a := a
  pos := W.lt
  space := W.slab
  lapse_le p hp := by
    rw [(W.slab_fields p).1]
    exact (W.lapse p.1 hp.1 p.2).2
  vacuum := BufferWindow.vacuum W.window W.smooth
  maximal p hp := (shape_trace W.slab ⟨p.1,hp.1⟩ p.2).trans
    (BufferWindow.trace_zero W.window ⟨p.1,hp.1⟩ W.smooth p.2)

/-- The initial metric and the initial second form of the chart are those of the datum. -/
theorem record_initial :
    Coulomb.InitialFrame.chartMetric (recordChart W) = C.g ∧
      chartSecond (recordChart W) = formField C.k := by
  have h₁ : LowReference.chartMetric d C.x 0 = C.g := (initial_leaf C d).1
  constructor
  · refine Eq.trans (funext fun x => ?_) h₁
    exact (W.slab_fields (0,x)).2
  · refine congrArg formField ?_
    exact (BufferWindow.second_eq W.window (startTime (recordChart W)) W.smooth).trans
      (initial_second C d)

/-- The arrays of the initial data. -/
theorem record_arrays : leafGram (recordChart W).space 0 = components C.g ∧
    leafSecond (recordChart W).space 0 = components C.k := by
  obtain ⟨h₁,h₂⟩ := record_initial W
  constructor
  · rw [← Coulomb.InitialFrame.chart_matrix (recordChart W),h₁]
    exact matrix_components C.g
  · rw [← Coulomb.InitialFrame.chart_components (recordChart W),h₂]
    rfl

/-- The weighted size of the chart is that of the datum. -/
theorem record_size : chartSize (recordChart W) =
    Elliptic.ReferenceChart.weighted 2 (-1/2) (fun x => components C.g x - 1) +
      Elliptic.ReferenceChart.weighted 1 (-3/2) (components C.k) := by
  obtain ⟨h₁,h₂⟩ := record_arrays W
  rw [chartSize,h₁,h₂]

/-- The initial lapse of the chart tends to one at infinity. -/
theorem record_lapse :
    Tendsto (fun x : X => (recordChart W).space.n (0,x)) (cocompact X) (𝓝 1) :=
  (lapse_infinity C d ⟨0,J.zero⟩).congr fun x => ((W.slab_fields (0,x)).1).symm

include W in
/-- The metric of the datum, its inverse and its gradient belong to the spaces of every order. -/
theorem record_classes : AllBounded (components C.g) ∧
    AllBounded (fun x => (components C.g x)⁻¹) ∧
    AllSobolev (classicalGradient (components C.g)) := by
  have h₁ : LowReference.chartMetric d C.x 0 = C.g := (initial_leaf C d).1
  have h₀ : (0:ℝ) ∈ Icc 0 a := left_mem_Icc.mpr W.lt.le
  refine ⟨fun m => ?_,fun m => ?_,fun m => ?_⟩
  · obtain ⟨u,-,hu⟩ := W.bounded_metric m
    exact ⟨u 0,h₁ ▸ hu 0 h₀⟩
  · obtain ⟨u,-,hu⟩ := W.bounded_inverse m
    exact ⟨u 0,h₁ ▸ hu 0 h₀⟩
  · obtain ⟨u,-,hu⟩ := W.metric_path m
    exact ⟨u 0,h₁ ▸ hu 0 h₀⟩

/-- If the chart satisfies the conclusion of Lemma `st:fd038-2:initial-chart`, the datum satisfies
the hypotheses of Corollary `st:coulomb:initial`. -/
theorem record_small (hW : Coulomb.Datum (Coulomb.InitialFrame.chartMetric (recordChart W))
      (chartSecond (recordChart W)) ∧
    Coulomb.eta (Coulomb.InitialFrame.chartMetric (recordChart W)) (chartSecond (recordChart W)) ≤
      ENNReal.ofReal Coulomb.InitialFrame.threshold) : SmallDatum C.g (formField C.k) := by
  obtain ⟨e₁,e₂⟩ := record_initial W
  obtain ⟨b₁,b₂,b₃⟩ := record_classes W
  rw [e₁,e₂] at hW
  rw [← matrix_components] at b₁ b₂ b₃
  exact ⟨hW.1,hW.2,b₁,b₂,b₃⟩

/-- The rotational norm and the divergence of a frame only depend on the metric. -/
theorem rotational_metric {g g' : BilinearField 𝓘(ℝ,X) X} (hg : IsRiemannian 𝓘(ℝ,X) g)
    (hg' : IsRiemannian 𝓘(ℝ,X) g') (h : g = g') (f : Fin 3 → X → X) :
    Coulomb.normH1 hg (Coulomb.rotational hg.toSmoothMetric f)
        (Coulomb.cov hg.toSmoothMetric (Coulomb.rotational hg.toSmoothMetric f)) =
      Coulomb.normH1 hg' (Coulomb.rotational hg'.toSmoothMetric f)
        (Coulomb.cov hg'.toSmoothMetric (Coulomb.rotational hg'.toSmoothMetric f)) ∧
    ∀ y, Coulomb.traceForm hg
        (Coulomb.cov hg.toSmoothMetric (Coulomb.rotational hg.toSmoothMetric f)) y =
      Coulomb.traceForm hg'
        (Coulomb.cov hg'.toSmoothMetric (Coulomb.rotational hg'.toSmoothMetric f)) y := by
  subst h
  exact ⟨rfl,fun _ => rfl⟩

/-- The frame `f₀` of the datum satisfies the hypotheses of the Fermi lemma for the record. -/
theorem record_frame (hs : SmallDatum C.g (formField C.k)) :
    let f := initialFrame C.g
    let Γ := Coulomb.rotational hs.riemannian.toSmoothMetric f
    Coulomb.Frame (LowReference.chartMetric d C.x 0) f ∧
      W.rotationalNorm ⟨0,left_mem_Icc.mpr W.lt.le⟩ f =
        Coulomb.normH1 hs.riemannian Γ (Coulomb.cov hs.riemannian.toSmoothMetric Γ) ∧
      ∀ y, Coulomb.traceForm (Coulomb.Leaf.riemannian W.slab ⟨0,left_mem_Icc.mpr W.lt.le⟩)
        (Coulomb.cov (Coulomb.Leaf.riemannian W.slab
          ⟨0,left_mem_Icc.mpr W.lt.le⟩).toSmoothMetric (Coulomb.rotational
            (Coulomb.Leaf.riemannian W.slab ⟨0,left_mem_Icc.mpr W.lt.le⟩).toSmoothMetric f)) y =
              0 := by
  intro f Γ
  have h₁ : LowReference.chartMetric d C.x 0 = C.g := (initial_leaf C d).1
  have h₂ := rotational_metric (Coulomb.Leaf.riemannian W.slab ⟨0,left_mem_Icc.mpr W.lt.le⟩)
    hs.riemannian (record_initial W).1 f
  refine ⟨h₁.symm ▸ hs.frame,h₂.1,fun y => (h₂.2 y).trans (hs.connection_trace y)⟩

end Curvature.Terminal.ReferenceBuffer
