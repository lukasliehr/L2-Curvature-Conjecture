import Curvature.Introduction.Development.Observer.Basic

/-!
# The clock splitting and contraction formulas

Definition 137.41 (`st:zp-s208:observer-norms`). The observer metric
is on the ambient tangent space. Its spatial summand uses the unique
preimage under the leaf differential. The ordered component formulas
include the empty product in rank zero.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal.Space
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} {J : Time.Domain}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Space I g J t) (s : J) {m : ℕ}

theorem observer_split (p : Leaf J t s) (U : TangentSpace I p.val) :
    let T := normal I g t p.val
    let a := -g p.val U T
    g p.val (U - a • T) T = 0 ∧
    ∃! Y : TangentSpace S p, mfderiv S I (inclusion J t s) p Y = U - a • T ∧
      h.slab.metric.observerFlat (h.slab.unit p.val) U U =
        a ^ 2 + inducedField S I (inclusion J t s) g p Y Y := by
  intro T a
  have ht : g p.val T T = -1 := h.slab.unit p.val
  have ha : g p.val U T = -a := (neg_neg _).symm
  have ho : g p.val (U - a • T) T = 0 := by
    rw [map_sub (g p.val),sub_apply,map_smul (g p.val),smul_apply,smul_eq_mul,ht,ha]
    ring
  have hk : mvfderiv I t p.val (U - a • T) = 0 := by
    rw [h.slab.metric.symm] at ho
    unfold T normal at ho
    rw [map_smul (g p.val),smul_apply,smul_eq_mul,h.slab.metric.gradient_pairing] at ho
    exact (mul_eq_zero.mp ho).resolve_left (neg_ne_zero.mpr (h.slab.lapse_pos _).ne')
  have hm : U - a • T ∈ LinearMap.range (mfderiv S I (inclusion J t s) p).toLinearMap := by
    rw [h.slab.tangent_eq_ker]
    exact hk
  obtain ⟨Y,hY⟩ := hm
  change mfderiv S I (inclusion J t s) p Y = _ at hY
  refine ⟨ho,Y,⟨hY,?_⟩,fun Z hZ => h.slab.immersion s p (hZ.1.trans hY.symm)⟩
  rw [h.slab.metric.observerFlat_apply,inducedField_apply,hY]
  change g p.val U U + 2 * g p.val U T * g p.val U T =
    a ^ 2 + g p.val (U - a • T) (U - a • T)
  rw [map_sub, map_smul,smul_eq_mul,ho,mul_zero,sub_zero,map_sub (g p.val),
    sub_apply,map_smul (g p.val),smul_apply,smul_eq_mul,h.slab.metric.symm p.val T U,ha]
  ring

omit [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem observer_positive (p : Leaf J t s) {U : TangentSpace I p.val} (hu : U ≠ 0) :
    0 < h.slab.metric.observerFlat (h.slab.unit p.val) U U :=
  h.slab.metric.observer_positive (h.slab.unit p.val) hu

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem observerLength_sq (A : ∀ p : Leaf J t s, Tensor (TangentSpace I p.val) 0 m)
    (p : Leaf J t s) (b : Basis ι ℝ (TangentSpace I p.val)) :
    let Q := Matrix.of fun i j => h.slab.metric.observerFlat (h.slab.unit p.val) (b i) (b j)
    h.observerLength s A p ^ 2 =
      ∑ i : Fin m → ι, ∑ j : Fin m → ι,
        Tensor.components b 0 m (A p) (Fin.elim0,i) * Tensor.components b 0 m (A p) (Fin.elim0,j) *
          ∏ a, Q⁻¹ (i a) (j a) := by
  rw [observerLength,h.slab.metric.observerNorm_sq,h.slab.metric.observerSquared_components _ b]
  simp only [Tensor.Index,Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0,
    Finset.univ_eq_empty,Finset.prod_empty,one_mul]

theorem spatialLength_sq (A : ∀ p : Leaf J t s, Tensor (TangentSpace S p) 0 m)
    (p : Leaf J t s) (b : Basis ι ℝ (TangentSpace S p)) :
    h.spatialLength s A p ^ 2 =
      ∑ i : Fin m → ι, ∑ j : Fin m → ι,
        Tensor.components b 0 m (A p) (Fin.elim0,i) * Tensor.components b 0 m (A p) (Fin.elim0,j) *
          ∏ a, Initial.inverseGram (h.slab.slice_metric s) b (i a) (j a) :=
  (h.slab.slice_metric s).covariant_square b (A p)

omit [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem observerJet_sq (j : ℕ) (p : Leaf J t s) (b : Basis ι ℝ (TangentSpace I p.val)) :
    h.observerLength s (h.curvatureJet s j) p ^ 2 =
      h.slab.metric.observerSq j (normal I g t p.val) b := by
  letI := tangent_finite I p.val
  rw [observerLength,h.slab.metric.observerNorm_sq,
    h.slab.metric.observerSquared_covariant _ b,curvatureJet,SmoothMetric.jetTensor,
    LinearEquiv.apply_symm_apply]
  rfl

end Curvature.Temporal.Space
