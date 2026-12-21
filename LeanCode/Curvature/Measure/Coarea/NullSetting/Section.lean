import Curvature.Measure.Coarea.NullSetting.Basic
import Curvature.Measure.Coarea.FoliationChart.Tangent

/-!
# Sections of temporal slices

The sections in st:coarea:null-setting are regular levels inside the
given slice manifolds, including any attained endpoints. We use the
induced area measure on the actual subtype. The image of its inclusion
differential is exactly the screen in the ambient tangent space.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea.NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)

local notation "S" => 𝓘(ℝ,V)

abbrev Plane := EuclideanSpace ℝ (Fin 2)
local notation "D" => 𝓘(ℝ,Plane)

abbrev sectionDomain (_h : NullSetting (V := V) I g J t P j u) (r : J) (c : ℝ) : Set (P r) :=
  {x | x ∈ (univ : Set (P r)) ∧ (u ∘ (j r)) x = c}

def sectionInclusion (r : J) (c : ℝ) : h.sectionDomain r c → M :=
  (j r) ∘ Subtype.val

theorem section_range (r : J) (c : ℝ) :
    range (h.sectionInclusion r c) = h.sectionSet r.val c := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨h.toTemporalSlab.level r x.val,x.property.2⟩
  · rintro ⟨ht,hu⟩
    obtain ⟨x,rfl⟩ := (show p ∈ range (j r) by rw [h.levels]; exact ht)
    exact ⟨⟨x,mem_univ _,hu⟩,rfl⟩

theorem section_embedding (r : J) (c : ℝ) : Topology.IsEmbedding (h.sectionInclusion r c) :=
  (h.embedding r).comp Topology.IsEmbedding.subtypeVal

variable [IsManifold I ∞ M] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]

include h in
omit [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] in
theorem label_deriv (r : J) (x : P r) (v : TangentSpace S x) :
    mvfderiv S (u ∘ j r) x v =
      mvfderiv I u (j r x) (mfderiv S I (j r) x v) :=
  mfderiv_comp_apply x (h.smooth_u.mdifferentiable _) ((h.smooth r).mdifferentiable (by simp) x) v

include h in
theorem label_surjective (r : J) (x : P r) :
    Function.Surjective (mvfderiv S (u ∘ j r) x) := by
  intro z
  obtain ⟨v,hv⟩ := h.labels_surjective (j r x) (0,z)
  have ht : v ∈ LinearMap.ker (mvfderiv I t (j r x)).toLinearMap := congrArg Prod.fst hv
  rw [← h.toTemporalSlab.tangent_eq_ker r x] at ht
  obtain ⟨w,rfl⟩ := ht
  exact ⟨w,(h.label_deriv r x w).trans (congrArg Prod.snd hv)⟩

variable [FiniteDimensional ℝ V]

theorem gradient_slice (r : J) (x : P r) :
    mfderiv S I (j r) x (gradient S (inducedField S I (j r) g) (u ∘ j r) x) =
      h.grad (j r x) := by
  have ht : h.grad (j r x) ∈ LinearMap.ker (mvfderiv I t (j r x)).toLinearMap :=
    h.grad_tangent _
  rw [← h.toTemporalSlab.tangent_eq_ker r x] at ht
  obtain ⟨w,hw⟩ := ht
  have hW : w = gradient S (inducedField S I (j r) g) (u ∘ j r) x := by
    apply (h.toTemporalSlab.slice_metric r).toSmoothMetric.gradient_unique
    intro v
    rw [inducedField_apply,h.label_deriv]
    change g (j r x) ((mfderiv S I (j r) x).toLinearMap w) _ = _
    rw [hw,h.grad_pair (h.toTemporalSlab.dt_slice r x v)]
  rw [← hW]
  exact hw

def split (_h : NullSetting (V := V) I g J t P j u) : V ≃L[ℝ] ℝ × Plane :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_prod, finrank_self, _h.spatial,
    finrank_euclideanSpace_fin])

theorem embedded (r : J) (c : ℝ) :
    IsEmbeddedSlice (V := V) ℝ Plane (h.sectionDomain r c) :=
  embedded_level h.split (by simp [Plane]) isOpen_univ
    ((scalar_contMDiff h.smooth_u).comp (h.smooth r)).contMDiffOn
    (fun p _ => h.label_surjective r p) c

theorem section_smooth (r : J) (c : ℝ) :
    letI := (h.embedded r c).charted
    ContMDiff D I ∞ (h.sectionInclusion r c) := by
  letI := (h.embedded r c).charted
  letI := (h.embedded r c).manifold
  exact (h.smooth r).comp (h.embedded r c).inclusion_smooth

theorem section_deriv (r : J) (c : ℝ) (x : h.sectionDomain r c) :
    letI := (h.embedded r c).charted
    mfderiv D I (h.sectionInclusion r c) x =
      (mfderiv S I (j r) x.val).comp (mfderiv D S (Subtype.val : h.sectionDomain r c → P r) x) := by
  letI := (h.embedded r c).charted
  letI := (h.embedded r c).manifold
  exact mfderiv_comp x ((h.smooth r).mdifferentiable (by simp) x.val)
    ((h.embedded r c).inclusion_smooth.mdifferentiable (by simp) x)

theorem section_injective (r : J) (c : ℝ) (x : h.sectionDomain r c) :
    letI := (h.embedded r c).charted
    Function.Injective (mfderiv D I (h.sectionInclusion r c) x) := by
  letI := (h.embedded r c).charted
  rw [h.section_deriv]
  exact (h.immersion r x.val).comp ((h.embedded r c).inclusion_injective_deriv x)

theorem section_tangent (r : J) (c : ℝ) (x : h.sectionDomain r c) :
    letI := (h.embedded r c).charted
    LinearMap.range (mfderiv D I (h.sectionInclusion r c) x).toLinearMap =
      (h.screen (h.sectionInclusion r c x)).plane := by
  letI := (h.embedded r c).charted
  letI := (h.embedded r c).manifold
  obtain ⟨C,hC⟩ := adapted_chart h.split isOpen_univ (mem_univ x.val)
    ((scalar_contMDiff h.smooth_u).comp (h.smooth r)).contMDiffOn (h.label_surjective r x.val)
  ext v
  rw [h.section_deriv, h.screen_iff]
  constructor
  · rintro ⟨w,rfl⟩
    let y := mfderiv D S (Subtype.val : h.sectionDomain r c → P r) x w
    exact ⟨h.toTemporalSlab.dt_slice _ _ y, (h.label_deriv r x.val y).symm.trans
      ((C.tangent_iff (h.embedded r c) x hC y).mp ⟨w,rfl⟩)⟩
  · rintro ⟨ht,hu⟩
    have H : v ∈ LinearMap.ker (mvfderiv I t (j r x.val)).toLinearMap := ht
    rw [← h.toTemporalSlab.tangent_eq_ker] at H
    obtain ⟨w,rfl⟩ := H
    have hw := (C.tangent_iff (h.embedded r c) x hC w).mpr ((h.label_deriv r _ w).trans hu)
    obtain ⟨z,rfl⟩ := hw
    exact ⟨z,rfl⟩

theorem section_metric_eq (r : J) (c : ℝ) :
    letI := (h.embedded r c).charted
    inducedField D I (h.sectionInclusion r c) g =
      inducedField D S (Subtype.val : h.sectionDomain r c → P r) (inducedField S I (j r) g) := by
  letI := (h.embedded r c).charted
  funext x
  ext v w
  rw [inducedField_apply, h.section_deriv]
  rfl

theorem section_metric (r : J) (c : ℝ) :
    letI := (h.embedded r c).charted
    IsRiemannian D (inducedField D I (h.sectionInclusion r c) g) := by
  letI := (h.embedded r c).charted
  rw [h.section_metric_eq]
  exact (h.embedded r c).smooth_metric_of_positive (h.toTemporalSlab.slice_metric r)

variable [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)] [∀ r, SecondCountableTopology (P r)]

def area (r : J) (c : ℝ) : MeasureTheory.Measure (h.sectionDomain r c) :=
  letI := (h.embedded r c).charted
  letI := (h.embedded r c).manifold
  (h.section_metric r c).toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ)

theorem area_empty (r : J) (c : ℝ) [IsEmpty (h.sectionDomain r c)] : h.area r c = 0 := by
  ext A _
  rw [Set.eq_empty_of_isEmpty A, MeasureTheory.measure_empty, MeasureTheory.measure_empty]

end Curvature.Coarea.NullSetting
