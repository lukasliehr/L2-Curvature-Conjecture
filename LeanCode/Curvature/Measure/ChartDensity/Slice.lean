import Curvature.Geometry.MetricDefinitions.Slice
import Curvature.Measure.ChartDensity

/-!
# From explicit affine slices to induced volume

Part 6, Proposition 30.9 (`sc:coarea:volume`), part (v), using the slice
definition in Part 2 (`st:geometry:metric-def`). The smooth structure on
the subtype is constructed from the supplied slice charts. No default
point is needed in an empty submanifold.
-/

open Filter MeasureTheory Set Module IsManifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Curvature

variable {V M N E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set M}

namespace SliceChart

variable (A : SliceChart (V := V) N E S) (q : S)

open scoped Classical in
def inverseParam (y : E) : S :=
  if hy : y ∈ A.target then ⟨A.chart.symm (A.insert y), A.inverse_mem hy⟩ else q

theorem inverseParam_apply {y : E} (hy : y ∈ A.target) :
    (A.inverseParam q y : M) = A.chart.symm (A.insert y) := by
  simp [inverseParam, hy]

theorem maps_project {z : S} (hz : z ∈ A.source) : A.project (A.chart z) ∈ A.target := by
  change A.insert (A.project (A.chart z)) ∈ A.chart.target
  rw [A.insert_project z.property hz]
  exact A.chart.map_source hz

def coordinates : OpenPartialHomeomorph S E where
  toFun z := A.project (A.chart z)
  invFun := A.inverseParam q
  source := A.source
  target := A.target
  map_source' _ hz := A.maps_project hz
  map_target' y hy := by
    change (A.inverseParam q y : M) ∈ A.chart.source
    rw [A.inverseParam_apply q hy]
    exact A.chart.map_target hy
  left_inv' z hz := by
    apply Subtype.ext
    rw [A.inverseParam_apply q (A.maps_project hz), A.insert_project z.property hz]
    exact A.chart.left_inv hz
  right_inv' y hy := by
    rw [A.inverseParam_apply q hy, A.chart.right_inv (show A.insert y ∈ A.chart.target from hy),
      A.project_insert]
  open_source := A.source_open
  open_target := A.target_open
  continuousOn_toFun :=
    A.project_smooth.continuous.comp_continuousOn
      (A.chart.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx ↦ hx))
  continuousOn_invFun := by
    apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
    exact (A.chart.continuousOn_symm.comp A.insert_smooth.continuous.continuousOn
      (fun _ hx ↦ hx)).congr (fun _ hy ↦ A.inverseParam_apply q hy)

theorem coordinates_transition (B : SliceChart (V := V) N E S) (r : S) :
    ContDiffOn ℝ ∞ ((B.coordinates r) ∘ (A.coordinates q).symm)
      ((A.coordinates q).target ∩ (A.coordinates q).symm ⁻¹' (B.coordinates r).source) := by
  have hm : (A.coordinates q).target ∩ (A.coordinates q).symm ⁻¹' (B.coordinates r).source ⊆
      A.overlap B := by
    intro y hy
    refine ⟨hy.1, ?_⟩
    change A.chart.symm (A.insert y) ∈ B.chart.source
    rw [← A.inverseParam_apply q hy.1]
    exact hy.2
  apply ((A.transition_smooth B).mono hm).congr
  intro y hy
  change B.project (B.chart (A.inverseParam q y)) = _
  rw [A.inverseParam_apply q hy.1]
  rfl

end SliceChart

namespace IsEmbeddedSlice

variable (hS : IsEmbeddedSlice (V := V) N E S)

/-- The subtype's charted space, using the last free coordinates of
each affine slice chart. -/
@[implicit_reducible] def charted : ChartedSpace E S where
  atlas := {e | ∃ (A : SliceChart (V := V) N E S) (q : S), e = A.coordinates q}
  chartAt q := (hS.2 q q.property).choose.coordinates q
  mem_chart_source q := (hS.2 q q.property).choose_spec
  chart_mem_atlas q := ⟨_, q, rfl⟩

lemma manifold : letI := hS.charted; IsManifold 𝓘(ℝ, E) ∞ S := by
  letI := hS.charted
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨A, q, rfl⟩ ⟨B, r, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    preimage_id, inter_univ, Function.comp_id, Function.id_comp,
    OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
  exact A.coordinates_transition q B r

theorem inclusion_smooth : letI := hS.charted
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (Subtype.val : S → M) := by
  letI := hS.charted
  letI := hS.manifold
  intro p
  let A := (hS.2 p p.property).choose
  have hp : p ∈ A.source := (hS.2 p p.property).choose_spec
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (A.coordinates p) p :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p) (mem_chart_source _ p)
  have he : A.insert (A.coordinates p p) ∈ A.chart.target := A.maps_project hp
  have hi := contMDiffAt_symm_of_mem_maximalAtlas A.smooth he
  apply (hi.comp p (A.insert_smooth.contMDiff.contMDiffAt.comp p hc)).congr_of_eventuallyEq
  filter_upwards [A.source_open.eventually_mem hp] with z hz
  change (z : M) = A.chart.symm (A.insert (A.project (A.chart z)))
  rw [A.insert_project z.property hz, A.chart.left_inv hz]

theorem inclusion_injective_deriv (p : S) : letI := hS.charted
    Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (Subtype.val : S → M) p) := by
  letI := hS.charted
  letI := hS.manifold
  let A := (hS.2 p p.property).choose
  have hp : p.val ∈ A.chart.source := (hS.2 p p.property).choose_spec
  have h := (A.project_smooth.contMDiff.contMDiffAt.comp (p : M)
    (contMDiffAt_of_mem_maximalAtlas A.smooth hp)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp p h (hS.inclusion_smooth.mdifferentiable (by simp) p)
  intro v w he
  apply (Atlas.differential (chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) p)
    (mem_chart_source E p)).injective
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((A.project ∘ A.chart) ∘ (Subtype.val : S → M)) p v =
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((A.project ∘ A.chart) ∘ (Subtype.val : S → M)) p w
  rw [hc]
  exact congrArg (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (A.project ∘ A.chart) (p : M)) he

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- The pullback computed via the manifold differential is precisely the
given slice metric in all the original free-coordinate charts. -/
theorem induced_in_slice (g : BilinearField 𝓘(ℝ, V) M)
    (A : SliceChart (V := V) N E S) (q : S) {y : E} (hy : y ∈ A.target) :
    letI := hS.charted
    Atlas.coefficients (A.coordinates q)
      (inducedField 𝓘(ℝ, E) 𝓘(ℝ, V) (Subtype.val : S → M) g) y = A.induced g y := by
  letI := hS.charted
  letI := hS.manifold
  let χ := A.coordinates q
  let j := (Subtype.val : S → M)
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ S :=
    subset_maximalAtlas (show χ ∈ atlas E S from ⟨A, q, rfl⟩)
  have he : j ∘ χ.symm =ᶠ[𝓝 y] A.chart.symm ∘ A.insert := by
    filter_upwards [A.target_open.eventually_mem hy] with z hz
    exact A.inverseParam_apply q hz
  have heq : j (χ.symm y) = A.chart.symm (A.insert y) := he.eq_of_nhds
  have hu := (contMDiffAt_symm_of_mem_maximalAtlas hχ hy).mdifferentiableAt (by simp)
  have hv := (contMDiffAt_symm_of_mem_maximalAtlas A.smooth hy).mdifferentiableAt (by simp)
  have hD := he.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, V))
  rw [mfderiv_comp _ (hS.inclusion_smooth.mdifferentiable (by simp) _) hu,
    mfderiv_comp _ hv (A.insert_smooth.contMDiff.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv, (A.hasFDerivAt_insert y).fderiv] at hD
  have h₁ (u : E) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) j (χ.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) χ.symm y u) =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) A.chart.symm (A.insert y) (A.vertical u) :=
    DFunLike.congr_fun hD u
  ext u v
  change g (j (χ.symm y)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) j (χ.symm y)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) χ.symm y u)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) j (χ.symm y)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) χ.symm y v)) = _
  erw [h₁, h₁, heq]
  rfl

variable [IsManifold 𝓘(ℝ, V) ∞ M] {g : BilinearField 𝓘(ℝ, V) M}

/-- The induced measure construction applies as soon as the restricted
metric is nondegenerate. This includes the empty slice. -/
theorem smooth_metric (hg : SmoothMetric 𝓘(ℝ, V) g) :
    letI := hS.charted
    (∀ p, Function.Injective (inducedField 𝓘(ℝ, E) 𝓘(ℝ, V) (Subtype.val : S → M) g p)) →
    SmoothMetric 𝓘(ℝ, E) (inducedField 𝓘(ℝ, E) 𝓘(ℝ, V) (Subtype.val : S → M) g) := by
  letI := hS.charted
  letI := hS.manifold
  exact smooth_inducedField hg (hS.inclusion_smooth.mdifferentiable (by simp))
    (chartExtensions_of_smooth hS.inclusion_smooth)

theorem smooth_metric_of_positive (hg : IsRiemannian 𝓘(ℝ, V) g) :
    letI := hS.charted
    IsRiemannian 𝓘(ℝ, E) (inducedField 𝓘(ℝ, E) 𝓘(ℝ, V) (Subtype.val : S → M) g) := by
  letI := hS.charted
  letI := hS.manifold
  have hi := hS.inclusion_injective_deriv
  refine ⟨hS.smooth_metric hg.toSmoothMetric
    (inducedField_nondegenerate_of_positive hg.positive hi), ?_⟩
  intro p v hv
  exact hg.positive _ _ (fun he ↦ hv (hi p (he.trans (map_zero _).symm)))

end IsEmbeddedSlice

end Curvature
