import Curvature.Recovery.ArrayDual.Fields
import Curvature.Recovery.ArrayDual.Maps

/-!
# The negative-order norm of a scalar on the slab

`st:massless-baseline:negative-def`. The norm `‖Q(t)‖` in `Ḣ⁻¹(Σ_t)` is the supremum of
`|∫ Q φ dμ_t|` over the real compact smooth tests with `‖dφ‖₂ ≤ 1`. It is the dual norm of an array
with one label, since the map from a function to the array with this one entry is an isometry of the
tests. The norm in `L²_t Ḣ⁻¹` uses Lebesgue measure on `[0,s]`. The sum rule, scaling and the
comparison of an array with its entries follow from the estimates on a leaf.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint ChartSpace)
open Recovery.ArrayDual
open Sobolev.Homogeneous (Test)

variable {s t : ℝ} {κ : Type*} [Fintype κ]

namespace Fields

variable (B : Fields s)

/-- The norm `‖Q(t)‖` in `Ḣ⁻¹(Σ_t)`, with values in `[0,∞]`. -/
def scalarDual (t : ℝ) (Q : ChartPoint → ℝ) : ℝ≥0∞ :=
  ⨆ (φ : Test ℝ) (_ : B.gradSize t φ ≤ 1), ENNReal.ofReal |∫ x, Q (t,x) * φ x ∂B.leaf t|

/-- The norm `‖Q‖` in `L²_t Ḣ⁻¹`, with Lebesgue measure on `[0,s]`. -/
def mixedDual (Q : ChartPoint → ℝ) : ℝ≥0∞ :=
  (∫⁻ t in Icc 0 s, B.scalarDual t Q ^ 2) ^ (1/2:ℝ)

/-- The norm of `t ↦ ‖Z(t)‖_{*,t}` in `L²(dt)` for a finite array. -/
def mixedArrayDual (Z : κ → ChartPoint → ℝ) : ℝ≥0∞ :=
  (∫⁻ t in Icc 0 s, B.arrayDual t Z ^ 2) ^ (1/2:ℝ)

theorem two_norm (f : ℝ → ℝ≥0∞) :
    eLpNorm f 2 (volume.restrict (Icc 0 s)) = (∫⁻ t in Icc 0 s, f t ^ 2) ^ (1/2:ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_two,enorm_eq_self]

theorem mixedDual_eq (Q : ChartPoint → ℝ) :
    B.mixedDual Q = eLpNorm (fun t => B.scalarDual t Q) 2 (volume.restrict (Icc 0 s)) :=
  (two_norm _).symm

theorem mixedArrayDual_eq (Z : κ → ChartPoint → ℝ) :
    B.mixedArrayDual Z = eLpNorm (fun t => B.arrayDual t Z) 2 (volume.restrict (Icc 0 s)) :=
  (two_norm _).symm

variable {B}

omit [Fintype κ] in
theorem scalar_slice {Q : ChartPoint → ℝ} (hQ : ContinuousOn Q (slab s)) (ht : t ∈ Icc 0 s) :
    Continuous fun x : ChartSpace => Q (t,x) :=
  (slab_product hQ).comp (by fun_prop : Continuous fun x : ChartSpace => ((⟨t,ht⟩ : Icc 0 s),x))

section Leaf

variable (H : B.MetricFamily) {Q : ChartPoint → ℝ}
include H

theorem MetricFamily.integral_scalar (ht : t ∈ Icc 0 s) (Q : ChartPoint → ℝ) (φ : ChartSpace → ℝ) :
    ∫ x, Q (t,x) * φ x ∂B.leaf t = action (fun x => B.g (t,x)) (fun x => Q (t,x)) φ := by
  rw [action,H.leafVolume_eq ht]
  exact integral_congr_ae (.of_forall fun x => mul_comm _ _)

theorem MetricFamily.scalarDual_eq (ht : t ∈ Icc 0 s) (Q : ChartPoint → ℝ) :
    B.scalarDual t Q = dualNorm (fun x => B.g (t,x)) fun x => Q (t,x) := by
  simp only [scalarDual,dualNorm,H.gradSize_eq ht,H.integral_scalar ht]

/-- An array with one label has the scalar norm of its entry, also at the value infinity. -/
theorem MetricFamily.arrayDual_unique [Unique κ] (ht : t ∈ Icc 0 s) (Z : κ → ChartPoint → ℝ) :
    B.arrayDual t Z = B.scalarDual t (Z default) := by
  rw [H.arrayDual_eq ht,H.scalarDual_eq ht]
  exact dualNorm_unique (H.leafAt ht) fun x => WithLp.toLp 2 fun a => Z a (t,x)

/-- The negative-order norm is the least constant in the test inequality. -/
theorem MetricFamily.scalarDual_le_iff (ht : t ∈ Icc 0 s) {c : ℝ≥0∞} : B.scalarDual t Q ≤ c ↔
    ∀ φ : Test ℝ, ENNReal.ofReal |∫ x, Q (t,x) * φ x ∂B.leaf t| ≤ c * B.gradSize t φ := by
  rw [H.scalarDual_eq ht]
  simp only [H.gradSize_eq ht,H.integral_scalar ht]
  exact dualNorm_le_iff (H.leafAt ht)

theorem MetricFamily.scalarDual_smul (ht : t ∈ Icc 0 s) (c : ℝ) :
    B.scalarDual t (fun z => c * Q z) = ENNReal.ofReal |c| * B.scalarDual t Q := by
  rw [H.scalarDual_eq ht,H.scalarDual_eq ht]
  exact dualNorm_smul _ c fun x => Q (t,x)

theorem MetricFamily.scalarDual_sum_le (ht : t ∈ Icc 0 s) {J : Type*} (E : Finset J)
    {Q : J → ChartPoint → ℝ} (hQ : ∀ j, ContinuousOn (Q j) (slab s)) :
    B.scalarDual t (fun z => ∑ j ∈ E, Q j z) ≤ ∑ j ∈ E, B.scalarDual t (Q j) := by
  simp only [H.scalarDual_eq ht]
  exact dualNorm_sum_le (H.leafAt ht) E fun j => scalar_slice (hQ j) ht

theorem MetricFamily.scalarDual_entry_le (ht : t ∈ Icc 0 s) (Z : κ → ChartPoint → ℝ) (a : κ) :
    B.scalarDual t (Z a) ≤ B.arrayDual t Z := by
  rw [H.scalarDual_eq ht,H.arrayDual_eq ht]
  exact dualNorm_entry_le (H.leafAt ht) (fun x => WithLp.toLp 2 fun a => Z a (t,x)) a

theorem MetricFamily.arrayDual_le_sum (ht : t ∈ Icc 0 s) {Z : κ → ChartPoint → ℝ}
    (hZ : ∀ a, ContinuousOn (Z a) (slab s)) :
    B.arrayDual t Z ≤ ∑ a, B.scalarDual t (Z a) := by
  simp only [H.scalarDual_eq ht,H.arrayDual_eq ht]
  exact dualNorm_le_sum (H.leafAt ht) (fun x => WithLp.toLp 2 fun a => Z a (t,x))
    (array_slice hZ ht)

end Leaf

section Time

variable (H : B.MetricFamily) {Q : ChartPoint → ℝ} (hQ : ContinuousOn Q (slab s))
include H

include hQ in
theorem MetricFamily.scalarDual_lower :
    LowerSemicontinuousOn (fun t => B.scalarDual t Q) (Icc 0 s) := by
  refine lowerSemicontinuous_restrict_iff.mp ?_
  have h : (Icc 0 s).restrict (fun t => B.scalarDual t Q) =
      fun t : Icc 0 s => dualNorm (fun x => B.g (t.val,x)) fun x => Q (t.val,x) :=
    funext fun t => H.scalarDual_eq t.property Q
  rw [h]
  exact dualNorm_lower (G := fun (t : Icc 0 s) x => B.g (t.val,x))
    (Z := fun (t : Icc 0 s) x => Q (t.val,x)) H.metric_continuous H.product_positive
    (slab_product hQ)

include hQ in
theorem MetricFamily.scalarDual_measurable : Measurable fun t : Icc 0 s => B.scalarDual t Q :=
  (lowerSemicontinuous_restrict_iff.mpr (H.scalarDual_lower hQ)).measurable

include hQ in
theorem MetricFamily.scalarDual_aemeasurable :
    AEMeasurable (fun t => B.scalarDual t Q) (volume.restrict (Icc 0 s)) :=
  (aemeasurable_restrict_iff_comap_subtype measurableSet_Icc).mpr
    (H.scalarDual_measurable hQ).aemeasurable

include hQ in
/-- `st:massless-baseline:negative-def`. -/
theorem MetricFamily.scalar_dual :
    LowerSemicontinuousOn (fun t => B.scalarDual t Q) (Icc 0 s) ∧
      (Measurable fun t : Icc 0 s => B.scalarDual t Q) ∧
      ∀ (t : ℝ) (ht : t ∈ Icc 0 s), B.scalarDual t Q < ⊤ →
        ∃ L : GradientCompletion ℝ (H.leafAt ht) →L[ℝ] ℝ,
          (∀ φ : Test ℝ, L (toCompletion _ (H.leafAt ht) φ) = ∫ x, Q (t,x) * φ x ∂B.leaf t) ∧
          ‖L‖ₑ = B.scalarDual t Q ∧
          ∀ L' : GradientCompletion ℝ (H.leafAt ht) →L[ℝ] ℝ,
            (∀ φ : Test ℝ, L' (toCompletion _ (H.leafAt ht) φ) = ∫ x, Q (t,x) * φ x ∂B.leaf t) →
              L' = L := by
  refine ⟨H.scalarDual_lower hQ,H.scalarDual_measurable hQ,fun t ht hf => ?_⟩
  simp only [H.integral_scalar ht]
  rw [H.scalarDual_eq ht] at hf ⊢
  exact completion_extension (H.leafAt ht) (scalar_slice hQ ht) hf

omit H in
theorem mixedDual_mono {Q Q' : ChartPoint → ℝ}
    (h : ∀ t ∈ Icc 0 s, B.scalarDual t Q ≤ B.scalarDual t Q') : B.mixedDual Q ≤ B.mixedDual Q' := by
  rw [mixedDual_eq,mixedDual_eq]
  exact eLpNorm_mono_enorm_ae ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall h))

theorem MetricFamily.mixedDual_smul (c : ℝ) :
    B.mixedDual (fun z => c * Q z) = ENNReal.ofReal |c| * B.mixedDual Q := by
  have h : ∀ᵐ t ∂volume.restrict (Icc 0 s),
      B.scalarDual t (fun z => c * Q z) ^ 2 = ENNReal.ofReal |c| ^ 2 * B.scalarDual t Q ^ 2 :=
    (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t ht => by
      rw [H.scalarDual_smul ht,mul_pow])
  rw [mixedDual,mixedDual,lintegral_congr_ae h,
    lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← ENNReal.rpow_two,← ENNReal.rpow_mul]
  norm_num

theorem MetricFamily.mixedDual_sum_le {J : Type*} (E : Finset J) {Q : J → ChartPoint → ℝ}
    (hQ : ∀ j, ContinuousOn (Q j) (slab s)) :
    B.mixedDual (fun z => ∑ j ∈ E, Q j z) ≤ ∑ j ∈ E, B.mixedDual (Q j) := by
  simp only [mixedDual_eq]
  refine (eLpNorm_mono_enorm_ae (g := fun t => ∑ j ∈ E, B.scalarDual t (Q j))
    ((ae_restrict_iff' measurableSet_Icc).mpr
      (.of_forall fun t ht => H.scalarDual_sum_le ht E hQ))).trans ?_
  have h := eLpNorm_sum_le (μ := volume.restrict (Icc 0 s)) (p := 2)
    (f := fun j t => B.scalarDual t (Q j)) (s := E)
    (fun j _ => (H.scalarDual_aemeasurable (hQ j)).aestronglyMeasurable) one_le_two
  exact (congrArg (fun f => eLpNorm f 2 (volume.restrict (Icc 0 s)))
    (Finset.sum_fn _ _).symm).trans_le h

theorem MetricFamily.mixedDual_entry_le (Z : κ → ChartPoint → ℝ) (a : κ) :
    B.mixedDual (Z a) ≤ B.mixedArrayDual Z := by
  rw [mixedDual_eq,mixedArrayDual_eq]
  exact eLpNorm_mono_enorm_ae ((ae_restrict_iff' measurableSet_Icc).mpr
    (.of_forall fun t ht => H.scalarDual_entry_le ht Z a))

theorem MetricFamily.mixedArrayDual_le_sum {Z : κ → ChartPoint → ℝ}
    (hZ : ∀ a, ContinuousOn (Z a) (slab s)) :
    B.mixedArrayDual Z ≤ ∑ a, B.mixedDual (Z a) := by
  simp only [mixedDual_eq,mixedArrayDual_eq]
  refine (eLpNorm_mono_enorm_ae (g := fun t => ∑ a, B.scalarDual t (Z a))
    ((ae_restrict_iff' measurableSet_Icc).mpr
      (.of_forall fun t ht => H.arrayDual_le_sum ht hZ))).trans ?_
  have h := eLpNorm_sum_le (μ := volume.restrict (Icc 0 s)) (p := 2)
    (f := fun a t => B.scalarDual t (Z a)) (s := Finset.univ)
    (fun a _ => (H.scalarDual_aemeasurable (hZ a)).aestronglyMeasurable) one_le_two
  exact (congrArg (fun f => eLpNorm f 2 (volume.restrict (Icc 0 s)))
    (Finset.sum_fn _ _).symm).trans_le h

end Time

end Fields

end Curvature.Optical.Lapse
