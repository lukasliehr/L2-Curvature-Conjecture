import Curvature.Geometry.ObserverTensor
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Measurability of observer contractions

Part 2, `st:geometry:observer-def` (3). The field may live over a subset with
a sigma-algebra containing its relative Borel sets. The more general formulation
uses a continuous map from the parameter space to the ambient manifold.
-/

open Filter Module Set IsManifold MeasureTheory TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

noncomputable section

namespace Curvature.Observer

open Chart

section Glue

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem measurable_of_open_cover [TopologicalSpace X] [SecondCountableTopology X]
    [OpensMeasurableSpace X] (S : ι → Set X) (ho : ∀ i, IsOpen (S i)) (hc : ∀ x, ∃ i, x ∈ S i)
    {f : X → Y} (h : ∀ i, Measurable fun x : S i => f x) : Measurable f := by
  obtain ⟨A, hA, he⟩ := isOpen_iUnion_countable S ho
  intro t ht
  have H (i : ι) : MeasurableSet (S i ∩ f ⁻¹' t) := by
    have H' := (ho i).measurableSet.subtype_image (h i ht)
    change MeasurableSet (Subtype.val '' ((Subtype.val : S i → X) ⁻¹' (f ⁻¹' t))) at H'
    rwa [Subtype.image_preimage_coe] at H'
  have hs : ⋃ i, S i = univ := eq_univ_of_forall (fun x => mem_iUnion.mpr (hc x))
  have hm := MeasurableSet.biUnion hA (fun i _ => H i)
  rwa [← iUnion₂_inter, he, hs, univ_inter] at hm

theorem inverse_matrix_measurable [Fintype ι] [DecidableEq ι] {Q : X → Matrix ι ι ℝ}
    (h : ∀ i j, Measurable fun x => Q x i j) (i j : ι) :
    Measurable fun x => (Q x)⁻¹ i j := by
  let G (u : ι → ι → ℝ) : Matrix ι ι ℝ := Matrix.of u
  have hG : Continuous G := continuous_matrix (fun i j => (continuous_apply j).comp
    (continuous_apply i))
  have hQ : Measurable (fun x i j => Q x i j) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ (h i)
  have hd : Measurable (fun x => (Q x).det) := hG.matrix_det.measurable.comp hQ
  have ha : Measurable (fun x => (Q x).adjugate i j) :=
    (hG.matrix_adjugate.matrix_elem i j).measurable.comp hQ
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact hd.inv.mul ha

end Glue

variable {E H M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [FiniteDimensional ℝ E] {g : BilinearField I M}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {r s : ℕ}

/-- The basis at `p` induced from the model basis by an extended chart. -/
def chartBasis (b : Basis ι ℝ E) (a p : M) (hp : p ∈ (extChartAt I a).source) :
    Basis ι ℝ (TangentSpace I p) :=
  b.map (chartD_invertible I hp).choose.symm.toLinearEquiv

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem chartBasis_map (b : Basis ι ℝ E) (a p : M) (hp : p ∈ (extChartAt I a).source) (i : ι) :
    chartD I a p (chartBasis b a p hp i) = b i := by
  let e := (chartD_invertible I hp).choose
  have he (v) : chartD I a p v = e v :=
    (DFunLike.congr_fun (chartD_invertible I hp).choose_spec v).symm
  rw [he]
  exact e.apply_symm_apply _

variable [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {j : X → M}

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_metric_entry (hg : SmoothMetric I g) (hj : Continuous j)
    (b : Basis ι ℝ E) (a : M) (ha : ∀ x, j x ∈ (extChartAt I a).source) (i k : ι) :
    Measurable (fun x => g (j x) (chartBasis b a (j x) (ha x) i)
      (chartBasis b a (j x) (ha x) k)) := by
  apply Continuous.measurable
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨G, U, A⟩ := hg.local_extension (j x) a (ha x)
  have hc := (continuousAt_extChartAt' (ha x)).comp (hj.continuousAt (x := x))
  have hG := A.metric.smooth.continuousOn.continuousAt (A.metric.isOpen.mem_nhds A.mem)
  have hC : ContinuousAt (G ∘ ((extChartAt I a) ∘ j)) x := ContinuousAt.comp hG hc
  have he := (hC.clm_apply (continuousAt_const (y := b i))).clm_apply
    (continuousAt_const (y := b k))
  apply he.congr_of_eventuallyEq
  filter_upwards [hc.preimage_mem_nhds (A.metric.isOpen.mem_nhds A.mem)] with y hy
  rw [← A.eval (ha y) hy, chartBasis_map, chartBasis_map]
  rfl

variable {T : ∀ x, TangentSpace I (j x)}
    {F : ∀ x, Tensor (TangentSpace I (j x)) r s}

/-- Measurable components over one chart patch give a measurable scalar contraction. -/
theorem measurable_observerSquared_patch (hg : IsLorentzian I g) (hj : Continuous j)
    (ht : ∀ x, g (j x) (T x) (T x) = -1)
    (b : Basis ι ℝ E) (a : M) (ha : ∀ x, j x ∈ (extChartAt I a).source)
    (hT : ∀ i, Measurable (fun x => (chartBasis b a (j x) (ha x)).repr (T x) i))
    (hF : ∀ P, Measurable (fun x => Tensor.components (chartBasis b a (j x) (ha x)) r s (F x) P)) :
    Measurable (fun x => hg.observerSquared (ht x) (F x)) := by
  let B (x : X) := chartBasis b a (j x) (ha x)
  let Q (x : X) := Matrix.of fun i k => hg.observerFlat (ht x) (B x i) (B x k)
  have hm := measurable_metric_entry hg.toSmoothMetric hj b a ha
  have hv (i : ι) : Measurable (fun x => g (j x) (B x i) (T x)) := by
    have H := Finset.measurable_fun_sum Finset.univ
      (fun k _ => (hT k).mul (hm i k))
    convert H using 1
    funext x
    calc
      _ = g (j x) (B x i) (∑ k, (B x).repr (T x) k • B x k) := by rw [Basis.sum_repr]
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]; rfl
  have hQ (i k : ι) : Measurable (fun x => Q x i k) := by
    simp only [Q, Matrix.of_apply, hg.observerFlat_apply]
    exact (hm i k).add ((measurable_const.mul (hv i)).mul (hv k))
  have hR := inverse_matrix_measurable hQ
  have he (x : X) := hg.observerSquared_components (ht x) (B x) (F x)
  simp_rw [he]
  apply Finset.measurable_fun_sum
  intro P _
  apply Finset.measurable_fun_sum
  intro Q' _
  exact ((hF P).mul (hF Q')).mul
    ((Finset.measurable_fun_prod _ fun k _ => hQ (P.1 k) (Q'.1 k)).mul
      (Finset.measurable_fun_prod _ fun k _ => hR (P.2 k) (Q'.2 k)))

/-- Global gluing on a second-countable parameter space. A subset of the
manifold with the relative topology and its inclusion is a special case. -/
theorem measurable_observerSquared [SecondCountableTopology X] (hg : IsLorentzian I g)
    (hj : Continuous j) (ht : ∀ x, g (j x) (T x) (T x) = -1) (b : Basis ι ℝ E)
    (hT : ∀ a i, Measurable (fun x : j ⁻¹' (extChartAt I a).source =>
      (chartBasis b a (j x) x.property).repr (T x) i))
    (hF : ∀ a P, Measurable (fun x : j ⁻¹' (extChartAt I a).source =>
      Tensor.components (chartBasis b a (j x) x.property) r s (F x) P)) :
    Measurable (fun x => hg.observerSquared (ht x) (F x)) := by
  apply measurable_of_open_cover (fun a => j ⁻¹' (extChartAt I a).source)
    (fun a => (isOpen_extChartAt_source a).preimage hj)
    (fun x => ⟨j x, mem_extChartAt_source (j x)⟩)
  intro a
  exact measurable_observerSquared_patch (j := fun x : j ⁻¹' (extChartAt I a).source => j x)
    (T := fun x => T x) (F := fun x => F x) hg (hj.comp continuous_subtype_val)
    (fun x => ht x) b a (fun x => x.property) (hT a) (hF a)

end Curvature.Observer
