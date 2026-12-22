import Curvature.Reduction.Size.Classes
import Curvature.Geometry.BorelNorm
import Curvature.Geometry.SpatialNorms

/-!
# Geometric Lᵖ sizes on measurable subsets

Definition `st:fm035-1:lp-size`. Use the measurable space induced
on a subset of the completion of the Borel space. The target map
can be the inclusion or its composite with a smooth embedding into
an ambient manifold with boundary. Only continuity is needed for
pulling the chart domains back.
-/

open Filter MeasureTheory Set Module TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Reduction.Size

variable {N : Type*} [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N]
    [SecondCountableTopology N] (μ : Measure N) {r s : ℕ}

scoped instance topology (μ : Measure N) : TopologicalSpace (NullMeasurableSpace N μ) :=
  inferInstanceAs (TopologicalSpace N)

scoped instance opens {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) : OpensMeasurableSpace (NullMeasurableSpace A μ) where
  borel_le := by
    intro u hu
    exact (show MeasurableSet (α := A) u from (le_of_eq (BorelSpace.measurable_eq (α := A)).symm) (show Set A from u) hu).nullMeasurableSet (μ := μ)

scoped instance second (μ : Measure N) : SecondCountableTopology (NullMeasurableSpace N μ) :=
  inferInstanceAs (SecondCountableTopology N)

variable {U : Set (NullMeasurableSpace N μ)}

/-- In the application μ is the Borel Riemannian volume. -/
def restricted (U : Set (NullMeasurableSpace N μ)) : Measure U :=
  μ.completion.comap Subtype.val

omit [TopologicalSpace N] [BorelSpace N] [SecondCountableTopology N] in
theorem restricted_apply (hu : MeasurableSet U) (t : Set U) :
    restricted μ U t = μ.completion (Subtype.val '' t) :=
  comap_subtype_coe_apply hu _ _

omit [TopologicalSpace N] [BorelSpace N] [SecondCountableTopology N] in
theorem zero_extension (hu : MeasurableSet U) (f : U → ℝ≥0∞) :
    (∫⁻ x, f x ∂restricted μ U) =
      ∫⁻ x in U, Function.extend Subtype.val f 0 x ∂μ.completion := by
  rw [← lintegral_subtype_comap hu]
  exact lintegral_congr fun x => (Subtype.val_injective.extend_apply f 0 x).symm

variable {E M H ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

theorem ambient {j : N → M} (hj : Continuous j) (b : Basis ι ℝ E)
    (q : ∀ x : U, LinearMap.BilinForm ℝ (TangentSpace I (j x.val)))
    (hs : ∀ x u v, q x u v = q x v u) (hp : ∀ x v, v ≠ 0 → 0 < q x v v)
    (hq : ∀ a i k, Continuous fun x : (fun y : U => j y.val) ⁻¹' (extChartAt I a).source =>
      let B := Observer.chartBasis b a (j x.val.val) x.property
      q x (B i) (B k))
    (F : ∀ x : U, Tensor (TangentSpace I (j x.val)) r s)
    (hF : Entries I (fun x : U => j x.val) b F) (p : ℝ≥0∞) :
    letI := fun x : M => tangent_finite I x
    let L := fun x : U => (q x).toDual (Tensor.positive_nondegenerate (hp x))
    Measurable (length L F) ∧ Measurable (fun x => ENNReal.ofReal (length L F x ^ p.toReal)) ∧
      (norm L (restricted μ U) p F < ⊤ → ∃ c : Classes L (restricted μ U) p r s,
        ENNReal.ofReal (classSize L (restricted μ U) c) = norm L (restricted μ U) p F) := by
  letI := fun x : M => tangent_finite I x
  let L := fun x : U => (q x).toDual (Tensor.positive_nondegenerate (hp x))
  have hc : Continuous (fun x : U => j x.val) := hj.comp continuous_subtype_val
  have hm := along hc b L F hs hq hF
  exact ⟨hm,measurable_power L F hm p,finite_class L (restricted μ U) F hm⟩

theorem induced {j : N → M} (hj : Continuous j) (b : Basis ι ℝ E)
    {g : BilinearField I M} (hg : IsRiemannian I g)
    (F : ∀ x : U, Tensor (TangentSpace I (j x.val)) r s)
    (hF : Entries I (fun x : U => j x.val) b F) :
    Measurable fun x => hg.tensorNorm (F x) :=
  tangent hg (show Continuous (fun x : U => j x.val) from hj.comp continuous_subtype_val) b F hF

/-- The subspace of classes admitting a representative with measurable
components. Disagreements are tested on tensors and include no choice
of frame in the equivalence relation. -/
def TensorClasses (j : U → M) (b : Basis ι ℝ E)
    (L : ∀ x : U, TangentSpace I (j x) ≃ₗ[ℝ] Dual ℝ (TangentSpace I (j x)))
    (p : ℝ≥0∞) (r s : ℕ) :=
  {c : Classes L (restricted μ U) p r s //
    ∃ F : Sections L (restricted μ U) p r s, Entries I j b F.val ∧
      Quotient.mk (same L (restricted μ U) p r s) F = c}

omit [FiniteDimensional ℝ E] in
theorem represents {j : U → M} (hj : Continuous j) (b : Basis ι ℝ E)
    (L : ∀ x : U, TangentSpace I (j x) ≃ₗ[ℝ] Dual ℝ (TangentSpace I (j x)))
    (hs : ∀ x u v, L x u v = L x v u)
    (hL : ∀ a i k, Continuous fun x : j ⁻¹' (extChartAt I a).source =>
      let B := Observer.chartBasis b a (j x) x.property
      L x (B i) (B k))
    {F : ∀ x : U, Tensor (TangentSpace I (j x)) r s}
    (hF : Entries I j b F) {p : ℝ≥0∞} (hp : norm L (restricted μ U) p F < ⊤) :
    ∃ c : TensorClasses μ j b L p r s, ENNReal.ofReal (classSize L (restricted μ U) c.val) =
      norm L (restricted μ U) p F := by
  let G : Sections L (restricted μ U) p r s := ⟨F,along hj b L F hs hL hF,hp⟩
  exact ⟨⟨Quotient.mk _ G,G,hF,rfl⟩,classSize_eq L _ G⟩

omit [TopologicalSpace N] [BorelSpace N] [SecondCountableTopology N] in
theorem restrict_norm (hu : MeasurableSet U)
    {V : N → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    (L : ∀ x, V x ≃ₗ[ℝ] Dual ℝ (V x)) (F : Field V r s) (p : ℝ≥0∞) :
    norm (V := fun x : U => V x.val) (fun x => L x.val) (restricted μ U) p
      (fun x => F x.val) =
      eLpNorm (α := NullMeasurableSpace N μ) (length L F) p (μ.completion.restrict U) := by
  let g : NullMeasurableSpace N μ → ℝ := length L F
  have he := (MeasurableEmbedding.subtype_coe hu).eLpNorm_map_measure
    (g := g) (p := p) (μ := restricted μ U)
  rw [restricted,map_comap_subtype_coe hu] at he
  exact he.symm

omit [TopologicalSpace N] [BorelSpace N] [SecondCountableTopology N] in
theorem whole {V : N → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    (L : ∀ x, V x ≃ₗ[ℝ] Dual ℝ (V x)) (F : Field V r s) (p : ℝ≥0∞) :
    norm (V := fun x : (Set.univ : Set (NullMeasurableSpace N μ)) => V x.val)
      (fun x => L x.val) (restricted μ Set.univ) p (fun x => F x.val) =
      eLpNorm (α := NullMeasurableSpace N μ) (length L F) p μ.completion := by
  exact (restrict_norm μ MeasurableSet.univ L F p).trans (by rw [Measure.restrict_univ])

section Spatial

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    [ChartedSpace A N] [IsManifold 𝓘(ℝ,A) ∞ N] {g : BilinearField 𝓘(ℝ,A) N}

theorem tensorLp (hg : IsRiemannian 𝓘(ℝ,A) g) (b : OrthonormalBasis ι ℝ A)
    {D : Set (hg.spatialSpace b)} (hd : MeasurableSet D)
    (F : Tensor.Field A N r s) (p : ℝ≥0∞) :
    norm (V := fun x : D => TangentSpace 𝓘(ℝ,A) (show N from x.val)) (fun x => hg.flat x.val)
      (restricted (hg.volumeMeasure b) D) p (fun x => F x.val) = hg.tensorLp b p D F :=
  restrict_norm (hg.volumeMeasure b) hd hg.flat F p

end Spatial

end Curvature.Reduction.Size
