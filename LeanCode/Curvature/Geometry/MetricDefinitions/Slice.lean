import Curvature.Geometry.MetricDefinitions.Core

/-!
# Embedded slices and their induced metric

Definition 10.13(4) (`st:geometry:metric-def`). The coordinate splitting
identifies the ambient model with the normal coordinates and the final
free coordinates. A slice is obtained by keeping the normal coordinates
constant. The splitting can vary from chart to chart.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    (N E : Type*) [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A slice chart with normal coordinates in `N` and free coordinates in `E`. -/
structure SliceChart (S : Set M) where
  chart : OpenPartialHomeomorph M V
  smooth : chart ∈ maximalAtlas 𝓘(ℝ, V) ∞ M
  split : V ≃L[ℝ] N × E
  level : N
  slice : ∀ p ∈ chart.source, p ∈ S ↔ (split (chart p)).1 = level

/-- Finiteness of the ambient dimension forces the complementary
dimension to be the codimension through each chart's linear splitting. -/
def IsEmbeddedSlice (S : Set M) : Prop :=
  1 ≤ finrank ℝ E ∧
  ∀ p ∈ S, ∃ A : SliceChart (V := V) N E S, p ∈ A.chart.source

variable {N E} {S : Set M}

namespace SliceChart

variable (A B : SliceChart (V := V) N E S)

def insert (y : E) : V := A.split.symm (A.level, y)
def project (v : V) : E := (A.split v).2

def vertical : E →L[ℝ] V :=
  A.split.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ N E)

theorem insert_smooth : ContDiff ℝ ∞ A.insert :=
  A.split.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)

theorem project_smooth : ContDiff ℝ ∞ A.project := A.split.contDiff.snd

theorem hasFDerivAt_insert (y : E) : HasFDerivAt A.insert A.vertical y :=
  A.split.symm.toContinuousLinearMap.hasFDerivAt.comp y
    ((hasFDerivAt_const A.level y).prodMk (hasFDerivAt_id y))

theorem vertical_apply (u : E) : A.vertical u = A.split.symm (0, u) := rfl

@[simp] theorem project_insert (y : E) : A.project (A.insert y) = y := by
  simp [project, insert]

theorem insert_project {p : M} (hp : p ∈ S) (hx : p ∈ A.chart.source) :
    A.insert (A.project (A.chart p)) = A.chart p := by
  unfold insert project
  rw [← (A.slice p hx).mp hp, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]

def source : Set S := Subtype.val ⁻¹' A.chart.source
def target : Set E := A.insert ⁻¹' A.chart.target

theorem source_open : IsOpen A.source := A.chart.open_source.preimage continuous_subtype_val
theorem target_open : IsOpen A.target := A.chart.open_target.preimage A.insert_smooth.continuous

theorem inverse_mem {y : E} (hy : y ∈ A.target) : A.chart.symm (A.insert y) ∈ S := by
  rw [A.slice _ (A.chart.map_target hy), A.chart.right_inv hy]
  simp [insert]

/-- The subspace topology gives a homeomorphism onto an open set of
the free coordinates, including when the codimension is zero. -/
def homeomorph : A.source ≃ₜ A.target where
  toFun p := ⟨A.project (A.chart p.val), by
    change A.insert (A.project (A.chart p.val)) ∈ A.chart.target
    rw [A.insert_project p.val.property p.property]
    exact A.chart.map_source p.property⟩
  invFun y := ⟨⟨A.chart.symm (A.insert y), A.inverse_mem y.property⟩,
    A.chart.map_target y.property⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact (congrArg A.chart.symm (A.insert_project p.val.property p.property)).trans
      (A.chart.left_inv p.property)
  right_inv y := by
    apply Subtype.ext
    exact (congrArg A.project (A.chart.right_inv y.property)).trans (A.project_insert _)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact A.project_smooth.continuous.comp
      (A.chart.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        (fun p => p.property))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact A.chart.continuousOn_symm.comp_continuous
      (A.insert_smooth.continuous.comp continuous_subtype_val) (fun y => y.property)

def overlap : Set E := A.target ∩ (A.chart.symm ∘ A.insert) ⁻¹' B.chart.source

def transition (y : E) : E := B.project (B.chart (A.chart.symm (A.insert y)))

theorem overlap_open : IsOpen (A.overlap B) :=
  (A.chart.isOpen_inter_preimage_symm B.chart.open_source).preimage A.insert_smooth.continuous

theorem insert_transition {y : E} (hy : y ∈ A.overlap B) :
    B.insert (A.transition B y) = B.chart (A.chart.symm (A.insert y)) :=
  B.insert_project (A.inverse_mem hy.1) hy.2

theorem transition_mapsTo : MapsTo (A.transition B) (A.overlap B) (B.overlap A) := by
  intro y hy
  change B.insert (A.transition B y) ∈ B.chart.target ∧
    B.chart.symm (B.insert (A.transition B y)) ∈ A.chart.source
  rw [A.insert_transition B hy, B.chart.left_inv (show A.chart.symm (A.insert y) ∈ B.chart.source from hy.2)]
  exact ⟨B.chart.map_source hy.2, A.chart.map_target hy.1⟩

theorem transition_leftInvOn :
    LeftInvOn (B.transition A) (A.transition B) (A.overlap B) := by
  intro y hy
  change A.project (A.chart (B.chart.symm (B.insert (A.transition B y)))) = y
  rw [A.insert_transition B hy, B.chart.left_inv (show A.chart.symm (A.insert y) ∈ B.chart.source from hy.2), A.chart.right_inv (show A.insert y ∈ A.chart.target from hy.1), A.project_insert]

theorem ambient_smooth {y : E} (hy : y ∈ A.overlap B) :
    ContDiffAt ℝ ∞ (B.chart ∘ A.chart.symm) (A.insert y) :=
  contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_of_mem_maximalAtlas B.smooth hy.2).comp (A.insert y)
      (contMDiffAt_symm_of_mem_maximalAtlas A.smooth hy.1))

theorem transition_smooth : ContDiffOn ℝ ∞ (A.transition B) (A.overlap B) := by
  apply (A.overlap_open B).contDiffOn_iff.mpr
  intro y hy
  exact B.project_smooth.contDiffAt.comp y
    ((A.ambient_smooth B hy).comp y A.insert_smooth.contDiffAt)

/-- Differentiate the equality of the inserted transition and ambient
transition on the open overlap. -/
theorem derivative_transition {y : E} (hy : y ∈ A.overlap B) (u : E) :
    B.vertical (fderiv ℝ (A.transition B) y u) =
      fderiv ℝ (B.chart ∘ A.chart.symm) (A.insert y) (A.vertical u) := by
  have he : B.insert ∘ A.transition B =ᶠ[𝓝 y] (B.chart ∘ A.chart.symm) ∘ A.insert :=
    eventuallyEq_of_mem ((A.overlap_open B).mem_nhds hy) fun _ hx => A.insert_transition B hx
  have h₁ := (B.hasFDerivAt_insert _).comp y
    (((A.transition_smooth B).contDiffAt ((A.overlap_open B).mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt
  have h₂ := ((A.ambient_smooth B hy).differentiableAt (by simp)).hasFDerivAt.comp y
    (A.hasFDerivAt_insert y)
  exact DFunLike.congr_fun (h₁.fderiv.symm.trans (he.fderiv_eq.trans h₂.fderiv)) u

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]

/-- Pullback onto the free coordinates. This is a tensor whether or not
the restriction of a metric of indefinite signature is nondegenerate. -/
def induced (g : BilinearField 𝓘(ℝ, V) M) (y : E) : Chart.Form E :=
  pullForm A.vertical (Atlas.coefficients A.chart g (A.insert y))

theorem induced_apply (g : BilinearField 𝓘(ℝ, V) M) (y u v : E) :
    A.induced g y u v =
      Atlas.coefficients A.chart g (A.insert y) (A.split.symm (0, u)) (A.split.symm (0, v)) := rfl

/-- The transformation law for the induced covariant two-tensor. -/
theorem induced_transition (g : BilinearField 𝓘(ℝ, V) M)
    {y : E} (hy : y ∈ A.overlap B) (u v : E) :
    A.induced g y u v = B.induced g (A.transition B y)
      (fderiv ℝ (A.transition B) y u) (fderiv ℝ (A.transition B) y v) := by
  have ha : A.insert y ∈ A.chart.target := hy.1
  have hb : A.chart.symm (A.insert y) ∈ B.chart.source := hy.2
  have he := Atlas.coefficients_transition A.smooth (A.chart.map_target ha)
    B.smooth hb g (A.vertical u) (A.vertical v)
  rw [A.chart.right_inv ha, ← A.insert_transition B hy, ← A.derivative_transition B hy,
    ← A.derivative_transition B hy] at he
  exact he

theorem induced_smooth [IsManifold 𝓘(ℝ, V) ∞ M] {g : BilinearField 𝓘(ℝ, V) M}
    (hg : SmoothMetric 𝓘(ℝ, V) g) : ContDiffOn ℝ ∞ (A.induced g) A.target := by
  have hg' := (smoothMetric_iff_entries.mp hg).2.2
  have h := (Atlas.smooth_entries_iff (finBasis ℝ V)).mp (hg' A.chart A.smooth)
  have hc := h.comp (s := A.target) A.insert_smooth.contDiffOn (fun _ hx => hx)
  apply (Atlas.smooth_entries_iff (finBasis ℝ E)).mp
  intro i j
  exact (hc.clm_apply (contDiffOn_const (c := A.vertical (finBasis ℝ E i)))).clm_apply
    (contDiffOn_const (c := A.vertical (finBasis ℝ E j)))

end SliceChart
end Curvature
