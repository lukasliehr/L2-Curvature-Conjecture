import Curvature.Geometry.BorelNorm.Along
import Curvature.Measure.CountableSubcover

/-!
# Measurable tensor lengths in a varying fibre

For `st:fm035-1:lp-size`, the components are only measurable. Both
the tangent and the ambient case use the full tangent basis of the
target chart, pulled back along the map of the base. The metric entries
are continuous and their inverse matrix varies continuously.
-/

open Filter MeasureTheory Set Module TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Reduction.Size

variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [Fintype ι] [DecidableEq ι] {r s : ℕ}

theorem frame {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    (b : ∀ x, Basis ι ℝ (V x)) (L : ∀ x, V x ≃ₗ[ℝ] Dual ℝ (V x))
    (F : ∀ x, Tensor (V x) r s) (hs : ∀ x u v, L x u v = L x v u)
    (hL : ∀ i j, Continuous fun x => L x (b x i) (b x j))
    (hF : ∀ k, Measurable fun x => Tensor.components (b x) r s (F x) k) :
    Measurable (fun x => Tensor.metricNorm (L x) (F x)) := by
  let Q := fun x => Matrix.of fun i j => L x (b x i) (b x j)
  have hc : Continuous Q := continuous_matrix hL
  have hd (x) : (Q x).det ≠ 0 := by
    letI := Module.Finite.of_basis (b x)
    have hn : (L x).toLinearMap.Nondegenerate := by
      apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
      intro u hu
      apply (L x).injective
      ext v
      rw [map_zero]
      exact hu v
    have he : Q x = LinearMap.BilinForm.toMatrix (b x) (L x).toLinearMap := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply]
      rfl
    rw [he]
    exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (b x)).mp hn
  have hi : Continuous (fun x => (Q x)⁻¹) := by
    refine continuous_iff_continuousAt.mpr fun x =>
      (continuousAt_matrix_inv (Q x) ?_).comp hc.continuousAt
    simpa only [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv] using
      continuousAt_inv₀ (hd x)
  have he (x) := Tensor.metricPair_components (b x) (L x) (hs x) (F x) (F x)
  simp_rw [Tensor.metricNorm,he]
  refine Measurable.sqrt (Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun j _ => ((hF i).mul (hF j)).mul ?_)
  exact (Finset.measurable_fun_prod _ fun k _ => (hL (i.1 k) (j.1 k)).measurable).mul
    (Finset.measurable_fun_prod _ fun k _ => (hi.matrix_elem (i.2 k) (j.2 k)).measurable)

variable [SecondCountableTopology X]

theorem glue {A Y : Type*} [MeasurableSpace Y] (f : X → Y) (U : A → Set X)
    (ho : ∀ a, IsOpen (U a)) (hc : ∀ x, ∃ a, x ∈ U a)
    (hf : ∀ a, Measurable fun x : U a => f x) : Measurable f := by
  obtain ⟨J,hJ,hcov⟩ := countable_subcover U ho
    (eq_univ_of_forall fun x => mem_iUnion.mpr (hc x))
  letI : Countable J := hJ.to_subtype
  intro t ht
  have he : f ⁻¹' t = ⋃ a : J, Subtype.val '' ((fun x : U a.val => f x) ⁻¹' t) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (show x ∈ ⋃ i ∈ J, U i by rw [hcov]; trivial)
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,⟨x,hx'⟩,hx,rfl⟩
    · intro hx
      obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
      exact hy
  rw [he]
  exact MeasurableSet.iUnion fun i => (ho i.val).measurableSet.subtype_image (hf i.val ht)

variable {E M H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {j : X → M}

open Observer (chartBasis)

def Entries (I : ModelWithCorners ℝ E H) [IsManifold I 1 M] (j : X → M) (b : Basis ι ℝ E)
    (F : ∀ x, Tensor (TangentSpace I (j x)) r s) : Prop :=
  ∀ a k, Measurable fun x : j ⁻¹' (extChartAt I a).source =>
    Tensor.components (chartBasis b a (j x) x.property) r s (F x) k

theorem along (hj : Continuous j) (b : Basis ι ℝ E)
    (L : ∀ x, TangentSpace I (j x) ≃ₗ[ℝ] Dual ℝ (TangentSpace I (j x)))
    (F : ∀ x, Tensor (TangentSpace I (j x)) r s)
    (hs : ∀ x u v, L x u v = L x v u)
    (hL : ∀ a i k, Continuous fun x : j ⁻¹' (extChartAt I a).source =>
      let B := chartBasis b a (j x) x.property
      L x (B i) (B k))
    (hF : Entries I j b F) : Measurable fun x => Tensor.metricNorm (L x) (F x) := by
  refine glue _ (fun a => j ⁻¹' (extChartAt I a).source)
    (fun a => (isOpen_extChartAt_source a).preimage hj)
    (fun x => ⟨j x,mem_extChartAt_source _⟩) ?_
  intro a
  exact frame (V := fun x : j ⁻¹' (extChartAt I a).source => TangentSpace I (j x))
    (fun x => chartBasis b a (j x) x.property) (fun x => L x) (fun x => F x)
    (fun x => hs x) (hL a) (hF a)

theorem tangent [FiniteDimensional ℝ E] {g : BilinearField I M} (hg : IsRiemannian I g)
    (hj : Continuous j) (b : Basis ι ℝ E) (F : ∀ x, Tensor (TangentSpace I (j x)) r s)
    (hF : Entries I j b F) : Measurable fun x => hg.tensorNorm (F x) :=
  along hj b (fun x => hg.flat (j x)) F (fun x => hg.symm (j x))
    (BorelNorm.continuous_flat hg.toSmoothMetric hj b) hF

end Curvature.Reduction.Size
