import Curvature.ScalarRegion.ConnectionProducts.Action
import Curvature.ScalarRegion.ConnectionProducts.ProductRule
import Curvature.Regional.Contraction

/-!
# Reduction to sixteen contracted matrix entries

Lemma 124.8 (`st:fm187-1:connection-products`). Each matrix unit
acts on the complete spatial contraction of the differentiated
array. The finite sum is bounded without picking any scalar
component before applying the contraction estimate.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Real Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.ScalarRegion.ConnectionProducts
open Tensor Cap
open Connection (Setting Mat sign D)
open Regional.Contraction (entryField)

variable {r s : ℕ}

def productEntry (U : Spatial → Mat) (W : Spatial → Entries Slot r s)
    (a b : Slot) := ∑ i, U i a b • W i

theorem units (U : Spatial → Mat) (W : Spatial → Entries Slot r s) :
    (∑ i, curvatureAction (U i) (W i)) =
      ∑ a, ∑ b, curvatureAction (Matrix.single a b 1) (productEntry U W a b) := by
  have he (i) : U i = ∑ a, ∑ b, U i a b • (Matrix.single a b 1 : Mat) := by
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  have h (i) : curvatureAction (U i) (W i) =
      ∑ a, ∑ b, U i a b • curvatureAction (Matrix.single a b 1) (W i) := by
    have hh := congrArg (actionLeft (W i)) (he i)
    simp only [map_sum,map_smul] at hh
    exact hh
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  change _ = actionRight (Matrix.single a b 1) (productEntry U W a b)
  rw [productEntry,map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (map_smul (actionRight (r := r) (s := s) (Matrix.single a b 1)) (U i a b) (W i)).symm

theorem unit_norm (a b : Slot) : ‖(Matrix.single a b 1 : Mat)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [frobenius_norm_sq]
  simp [Matrix.single_apply,ite_and]

theorem units_norm (U : Spatial → Mat) (W : Spatial → Entries Slot r s) :
    ‖∑ i, curvatureAction (U i) (W i)‖ ≤
      ((r+s : ℕ) : ℝ) * (∑ a, ∑ b, ‖productEntry U W a b‖) := by
  rw [units,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  exact (action_norm _ _).trans_eq (by rw [unit_norm,mul_one])

variable {M : Type*} [MeasurableSpace M] {μ : Measure M} {B : ℝ≥0∞}
    {V : Type*} [NormedAddCommGroup V]

private theorem summed_bound (f : Slot → Slot → M → V)
    (hm : ∀ a b, AEStronglyMeasurable (f a b) μ)
    (he : ∀ a b, eLpNorm (f a b) 2 μ ≤ B) :
    eLpNorm (fun p => ∑ a, ∑ b, ‖f a b p‖) 2 μ ≤ 16 * B := by
  have ht (a) : AEStronglyMeasurable (fun p => ∑ b, ‖f a b p‖) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun b _ => (hm a b).norm
  refine (Regional.Background.finite_triangle (fun a _ => ht a) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
  calc
    _ ≤ ∑ _a : Slot, ∑ _b : Slot, B := by
      refine Finset.sum_le_sum fun a _ => ?_
      refine (Regional.Background.finite_triangle (fun b _ => (hm a b).norm)
        (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [eLpNorm_norm]
      exact he _ _
    _ = _ := by simp [nsmul_eq_mul,← mul_assoc]; norm_num

theorem product_bound (U : M → Spatial → Mat) (W : M → Spatial → Entries Slot r s)
    (f : Slot → Slot → M → V) (hn : ∀ a b p, ‖productEntry (U p) (W p) a b‖ = ‖f a b p‖)
    (hm : ∀ a b, AEStronglyMeasurable (f a b) μ)
    (he : ∀ a b, eLpNorm (f a b) 2 μ ≤ B) :
    eLpNorm (fun p => ‖∑ i, curvatureAction (U p i) (W p i)‖) 2 μ ≤
      16 * ((r+s : ℕ) : ℝ≥0∞) * B := by
  let G := fun p => ∑ a, ∑ b, ‖f a b p‖
  let c : ℝ := ((r+s : ℕ) : ℝ)
  have hh (p) : ‖∑ i, curvatureAction (U p i) (W p i)‖ ≤ (c • G) p := by
    simpa only [hn,Pi.smul_apply,smul_eq_mul,G,c] using units_norm (U p) (W p)
  rw [eLpNorm_norm]
  refine (eLpNorm_mono_real hh).trans ?_
  rw [eLpNorm_const_smul,Real.enorm_of_nonneg (by unfold c; positivity)]
  refine (mul_le_mul_right (summed_bound f hm he) _).trans_eq ?_
  rw [show c = _ from rfl,ENNReal.ofReal_natCast]
  ring

section
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} (C : Setting I g t)

def spatialProduct (Z : Ambient I M r s) (p : M) :=
  ∑ i : Spatial, curvatureAction (C.A i.succ p) (dz C i.succ Z p)

end

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} (C : Setting I g t)

theorem covariant_product {n : ℕ} (Z : Ambient I M 0 n) (z : (Fin n → Slot) → M → ℝ)
    (hz : ∀ J p, z J p = array C Z p Fin.elim0 J)
    (hm : ∀ i j, AEStronglyMeasurable (entryField C i j z) μ)
    (he : ∀ i j, eLpNorm (entryField C i j z) 2 μ ≤ B) :
    eLpNorm (fun x => ‖∑ i : Spatial, curvatureAction (C.A i.succ x) (dz C i.succ Z x)‖) 2 μ ≤
      16 * (n:ℝ≥0∞) * B := by
  have hn (a b : Slot) (p : M) :
      ‖productEntry (fun i : Spatial => C.A i.succ p) (fun i => dz C i.succ Z p) a b‖ =
        ‖entryField C a b z p‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq,Fintype.sum_subsingleton _ Fin.elim0,EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) ?_
    have h : z j = fun q => array C Z q Fin.elim0 j := funext (hz j)
    simp only [productEntry,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      entryField,Regional.Contraction.pair_apply,Regional.Contraction.gradient,Setting.d,h]
    rfl
  simpa only [zero_add] using product_bound (fun p i => C.A i.succ p)
    (fun p i => dz C i.succ Z p) _ hn hm he

end Curvature.ScalarRegion.ConnectionProducts
