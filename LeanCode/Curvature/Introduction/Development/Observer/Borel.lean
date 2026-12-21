import Curvature.Introduction.Development.Observer.Lengths

/-!
# Borel observer and spatial lengths

Definition 137.41 (`st:zp-s208:observer-norms`). On each chart source
the inverse Gram entries and the tensor components are measurable for
the relative Borel structure. Countable gluing gives the result on the
full fibre, without passing to a completed measure.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal.Space
open Harmonic (X)
open Observer (chartBasis)

private theorem measurable_sum {N ι : Type*} [MeasurableSpace N]
    [Fintype ι] [DecidableEq ι] {m : ℕ} (Q : N → Matrix ι ι ℝ)
    (F : N → (Fin m → ι) → ℝ)
    (hq : ∀ i j, Measurable fun x => Q x i j)
    (hf : ∀ i, Measurable fun x => F x i) :
    Measurable (fun x => ∑ i : Fin m → ι, ∑ j : Fin m → ι,
      F x i * F x j * ∏ a, (Q x)⁻¹ (i a) (j a)) := by
  refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    ((hf i).mul (hf j)).mul (Finset.measurable_fun_prod _ fun a _ => ?_)
  exact Observer.inverse_matrix_measurable hq _ _

local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} {J : Time.Domain}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (h : Space I g J t) (s : J) {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] leaf_countable

/-- Borel components in each ambient chart, evaluated along the inclusion. -/
def AmbientBorel (b : Basis ι ℝ E) (A : ∀ p : Leaf J t s, Tensor (TangentSpace I p.val) 0 m) :
    Prop :=
  ∀ a i, Measurable (fun p : (inclusion J t s) ⁻¹' (extChartAt I a).source =>
    Tensor.components (chartBasis b a p.val.val p.property) 0 m (A p.val) (Fin.elim0,i))

def SpatialBorel (b : Basis ι ℝ X) (A : ∀ p : Leaf J t s, Tensor (TangentSpace S p) 0 m) :
    Prop :=
  ∀ (a : Leaf J t s) i, Measurable (fun p : (extChartAt S a).source =>
    Tensor.components (chartBasis b a p.val p.property) 0 m (A p.val) (Fin.elim0,i))

theorem measurable_observerLength_sq {b : Basis ι ℝ E}
    {A : ∀ p : Leaf J t s, Tensor (TangentSpace I p.val) 0 m} (ha : AmbientBorel s b A) :
    Measurable fun p => h.observerLength s A p ^ 2 := by
  apply Observer.measurable_of_open_cover (fun a => (inclusion J t s) ⁻¹' (extChartAt I a).source)
    (fun a => (isOpen_extChartAt_source a).preimage continuous_subtype_val)
    (fun p => ⟨p.val,mem_extChartAt_source _⟩)
  intro a
  let U := (inclusion J t s) ⁻¹' (extChartAt I a).source
  let B := fun p : U => chartBasis b a p.val.val p.property
  let Q := fun p : U => Matrix.of fun i j =>
    h.slab.metric.observerFlat (h.slab.unit p.val.val) (B p i) (B p j)
  let F := fun (p : U) i => Tensor.components (B p) 0 m (A p.val) (Fin.elim0,i)
  have hc := BorelNorm.continuous_observerFlat h.slab.metric
    (j := inclusion J t s) continuous_subtype_val (fun p => h.slab.unit p.val)
    (fun a => (h.normal_smooth s a).continuousOn) b a
  have he (p : U) := h.observerLength_sq s A p.val (B p)
  simp_rw [he]
  exact measurable_sum Q F (fun i j => (hc i j).measurable) (ha a)

theorem measurable_spatialLength_sq {b : Basis ι ℝ X}
    {A : ∀ p : Leaf J t s, Tensor (TangentSpace S p) 0 m} (ha : SpatialBorel s b A) :
    Measurable fun p => h.spatialLength s A p ^ 2 := by
  apply Observer.measurable_of_open_cover (fun a : Leaf J t s => (extChartAt S a).source)
    (fun a => isOpen_extChartAt_source a) (fun p => ⟨p,mem_extChartAt_source _⟩)
  intro a
  let B := fun p : (extChartAt S a).source => chartBasis b a p.val p.property
  let Q := fun p => Matrix.of fun i j =>
    (h.slab.slice_metric s).flat p.val (B p i) (B p j)
  let F := fun p i => Tensor.components (B p) 0 m (A p.val) (Fin.elim0,i)
  have hc := BorelNorm.continuous_flat (h.slab.slice_metric s).toSmoothMetric continuous_id b a
  have he (p : (extChartAt S a).source) := h.spatialLength_sq s A p.val (B p)
  simp_rw [he]
  exact measurable_sum Q F (fun i j => (hc i j).measurable) (ha a)

private theorem measurable_of_square {N : Type*} [MeasurableSpace N] {f : N → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hm : Measurable fun x => f x ^ 2) : Measurable f := by
  have he : f = Real.sqrt ∘ (fun x => f x ^ 2) := funext fun x => (Real.sqrt_sq (hf x)).symm
  exact he.symm ▸ Real.continuous_sqrt.measurable.comp hm

theorem measurable_observerLength {b : Basis ι ℝ E}
    {A : ∀ p : Leaf J t s, Tensor (TangentSpace I p.val) 0 m} (ha : AmbientBorel s b A) :
    Measurable (h.observerLength s A) :=
  measurable_of_square (fun _ => Real.sqrt_nonneg _) (h.measurable_observerLength_sq s ha)

theorem measurable_spatialLength {b : Basis ι ℝ X}
    {A : ∀ p : Leaf J t s, Tensor (TangentSpace S p) 0 m} (ha : SpatialBorel s b A) :
    Measurable (h.spatialLength s A) :=
  measurable_of_square (fun _ => Real.sqrt_nonneg _) (h.measurable_spatialLength_sq s ha)

omit [∀ s : J, IsManifold S ∞ (Leaf J t s)] [SecondCountableTopology M] in
theorem curvatureJet_borel (b : Basis ι ℝ E) (j : ℕ) :
    AmbientBorel s b (h.curvatureJet s j) := by
  intro a i
  exact (BorelNorm.continuous_components (j := inclusion J t s) continuous_subtype_val
    (h.slab.metric.regular_jetTensor h.atlas b j) a (Fin.elim0,i)).measurable

end Curvature.Temporal.Space
