import Curvature.Measure.Coarea.NullSetting.Section
import Curvature.Optical.HessianProjection.OnePhase
import Curvature.Tensor.Derivative

/-!
# Derivatives on the sections of a phase

Definition `st:A-exact:notation`, the sections `P_{t,z} = Σ_t ∩ {u = z}`. A nonempty section is a
regular surface with tangent plane `N^⊥` in the slice (`NullSetting.embedded`, `section_tangent`).
It carries the induced metric. The gradient, the Hessian and the covariant derivative of the Hessian
of a scalar are formed with the induced Levi-Civita connection. The gradient is the screen
projection of the ambient gradient, and the connection is the screen projection of the ambient one.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.HessianProjection

open InducedConnection (projection projection_pair)
open Coarea (NullSetting)
open Coarea.NullSetting (Plane)

variable {E F H K P N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P]
  [TopologicalSpace N] [ChartedSpace H P] [ChartedSpace K N] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [IsManifold I ∞ P] [IsManifold J ∞ N] {h : BilinearField J N} {j : P → N} {p : P}

omit [IsManifold J ∞ N] in
/-- The orthogonal projection onto a submanifold is determined by its pairings. -/
theorem projection_unique (hg : SmoothMetric I (inducedField I J j h)) {z : TangentSpace J (j p)}
    {w : TangentSpace I p} (hw : ∀ y : TangentSpace I p,
      h (j p) (mfderiv I J j p w) (mfderiv I J j p y) = h (j p) z (mfderiv I J j p y)) :
    projection hg p z = w := by
  refine hg.nondegenerate p (ContinuousLinearMap.ext fun y => ?_)
  rw [projection_pair]
  exact (hw y).symm

end Curvature.Optical.HessianProjection

namespace Curvature.Optical.HessianProjection

open InducedConnection (projection projection_pair)
open Coarea (NullSetting)
open Coarea.NullSetting (Plane)

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ} {P : J → Type*}
    [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u) (r : J) (z : ℝ)

local notation "D" => 𝓘(ℝ,Plane)

omit [FiniteDimensional ℝ V] [IsManifold I ∞ M] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] in
/-- Every point of the slab lies on exactly one section. -/
theorem level_through (h : NullSetting (V := V) I g J t P j u) (p : M) :
    (∃ x, h.sectionInclusion ⟨t p,h.values p⟩ (u p) x = p) ∧
    ∀ (r : J) (z : ℝ) (x : h.sectionDomain r z), h.sectionInclusion r z x = p →
      r.val = t p ∧ z = u p := by
  refine ⟨?_,fun r z x hx => ?_⟩
  · have hp : p ∈ range (h.sectionInclusion ⟨t p,h.values p⟩ (u p)) := by
      rw [h.section_range]
      exact ⟨rfl,rfl⟩
    exact hp
  · have hp : p ∈ range (h.sectionInclusion r z) := ⟨x,hx⟩
    rw [h.section_range] at hp
    exact ⟨hp.1.symm,hp.2.symm⟩

/-- The tensors `G, ∇^PG, (∇^P)²G, (∇^P)³G, …` of a scalar on the section `P_{r,z}`. Order two is
the Hessian and order three its covariant derivative. The new direction is the first slot. -/
def sectionJet (G : M → ℝ) : (k : ℕ) → letI := (h.embedded r z).charted
    Tensor.Field Plane (h.sectionDomain r z) 0 k
  | 0 => letI := (h.embedded r z).charted
    Tensor.scalar Plane (G ∘ h.sectionInclusion r z)
  | k + 1 => letI := (h.embedded r z).charted
    letI := (h.embedded r z).manifold
    Tensor.covariantDerivative (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (h.section_metric r z).toSmoothMetric (sectionJet G k)

/-- The second tensor is the Hessian of the restriction to the section. -/
theorem sectionJet_two (G : M → ℝ) : letI := (h.embedded r z).charted
    letI := (h.embedded r z).manifold
    sectionJet h r z G 2 = Tensor.hessian (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (h.section_metric r z).toSmoothMetric (G ∘ h.sectionInclusion r z) := rfl

/-- The length of the derivatives of a complex scalar on the section. -/
def sectionLength (G : M → ℂ) (k : ℕ) (x : h.sectionDomain r z) : ℝ :=
  letI := (h.embedded r z).charted
  letI := (h.embedded r z).manifold
  Tensor.complexMetricNorm ((h.section_metric r z).flat x)
    (sectionJet h r z (fun q => (G q).re) k x,sectionJet h r z (fun q => (G q).im) k x)

/-- The length is the square sum of the moduli of the components in any orthonormal frame. -/
theorem sectionLength_frame (G : M → ℂ) (k : ℕ) (x : h.sectionDomain r z)
    {ι : Type*} [Fintype ι] [DecidableEq ι] : letI := (h.embedded r z).charted
    ∀ {e : Basis ι ℝ (TangentSpace D x)}, (∀ i k, inducedField D I (h.sectionInclusion r z) g x
        (e i) (e k) = if i = k then 1 else 0) →
      sectionLength h r z G k x = √(∑ i, ‖Tensor.complexComponents e
        (sectionJet h r z (fun q => (G q).re) k x,
          sectionJet h r z (fun q => (G q).im) k x) i‖ ^ 2) := by
  letI := (h.embedded r z).charted
  letI := (h.embedded r z).manifold
  intro e he
  exact Tensor.complexMetricNorm_ortho he _

variable {r z} {x : h.sectionDomain r z}

/-- The projection onto a section is the screen projection. -/
theorem section_projection (Z : TangentSpace I (h.sectionInclusion r z x)) :
    letI := (h.embedded r z).charted
    letI := (h.embedded r z).manifold
    mfderiv D I (h.sectionInclusion r z) x (projection (h.section_metric r z).toSmoothMetric x Z) =
      (jet h (h.sectionInclusion r z x)).proj Z := by
  letI := (h.embedded r z).charted
  letI := (h.embedded r z).manifold
  have hs := h.screen_valid (h.sectionInclusion r z x)
  have hw := hs.proj_mem Z
  rw [← h.section_tangent r z x] at hw
  obtain ⟨w,hw⟩ := hw
  have he : projection (h.section_metric r z).toSmoothMetric x Z = w := by
    refine projection_unique _ fun y => ?_
    have hy : mfderiv D I (h.sectionInclusion r z) x y ∈
        (h.screen (h.sectionInclusion r z x)).plane := by
      rw [← h.section_tangent r z x]
      exact ⟨y,rfl⟩
    change g _ ((mfderiv D I (h.sectionInclusion r z) x).toLinearMap w) _ = _
    rw [hw]
    exact (h.screen (h.sectionInclusion r z x)).proj_pair Z ⟨_,hy⟩
  rw [he,← projection_eq]
  exact hw

/-- The gradient on a section is the screen projection of the spacetime gradient. -/
theorem section_gradient {G : M → ℝ}
    (hG : MDifferentiableAt I 𝓘(ℝ,ℝ) G (h.sectionInclusion r z x)) :
    letI := (h.embedded r z).charted
    mfderiv D I (h.sectionInclusion r z) x
        (gradient D (inducedField D I (h.sectionInclusion r z) g) (G ∘ h.sectionInclusion r z) x) =
      (jet h (h.sectionInclusion r z x)).proj (gradient I g G (h.sectionInclusion r z x)) := by
  letI := (h.embedded r z).charted
  letI := (h.embedded r z).manifold
  rw [← section_projection]
  refine congrArg _ (Eq.symm ?_)
  refine (h.section_metric r z).toSmoothMetric.gradient_unique _ _ fun y => ?_
  rw [projection_pair,h.metric.toSmoothMetric.gradient_pairing]
  exact (mfderiv_comp_apply x hG ((h.section_smooth r z).mdifferentiable (by simp) x) y).symm

/-- The induced connection `∇^P` is the screen projection of the ambient connection. -/
theorem section_connection {Z : ∀ q : M, TangentSpace I q}
    (hZ : MDifferentiableAt I I.tangent (T% Z) (h.sectionInclusion r z x)) :
    letI := (h.embedded r z).charted
    letI := (h.embedded r z).manifold
    ∀ {Y : ∀ y : h.sectionDomain r z, TangentSpace D y},
      MDifferentiableAt D (𝓘(ℝ,Plane)).tangent (T% Y) x →
      (∀ᶠ y in 𝓝 x, Z (h.sectionInclusion r z y) =
        mfderiv D I (h.sectionInclusion r z) y (Y y)) → ∀ v : TangentSpace D x,
      mfderiv D I (h.sectionInclusion r z) x
          ((h.section_metric r z).toSmoothMetric.vectorDerivative Y x v) =
        (jet h (h.sectionInclusion r z x)).proj (h.der Z (h.sectionInclusion r z x)
          (mfderiv D I (h.sectionInclusion r z) x v)) := by
  letI := (h.embedded r z).charted
  letI := (h.embedded r z).manifold
  intro Y hY hYZ v
  rw [← section_projection,← projected_extension (h.section_metric r z).toSmoothMetric
    h.metric.toSmoothMetric (h.section_smooth r z)
    (chartExtensions_of_smooth (h.section_smooth r z)) hY hZ hYZ v]

end Curvature.Optical.HessianProjection
