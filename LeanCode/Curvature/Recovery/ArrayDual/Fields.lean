import Curvature.ProductSlab.Sources.Mixed
import Curvature.Recovery.ArrayDual.Completion
import Curvature.Recovery.ArrayDual.Lower

/-!
# The measurable dual norm of an array on the slab

`st:fd171-2:array-dual`. The leaves are the slices of `[0,s] × ℝ³` with a smooth family of metrics
and the volumes `√det g dx`. The tests are compact smooth functions on `ℝ³` with finitely many real
components, and the length of the componentwise differential is the square sum of the scalar
gradient lengths. The extended dual norm of an array that is continuous on the closed slab is lower
semicontinuous and Borel in time. At every time where it is finite, the pairing extends uniquely to
the gradient completion of the tests, and the operator norm is the dual norm.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint ChartSpace)
open Chart (Form gram)
open Framed (regular)
open Recovery.ArrayDual
open Restart.Completed (Positive axes leafVolume length pair_frame)
open Sobolev (axis)
open Sobolev.Homogeneous (Test)

variable {s t : ℝ} {κ : Type*} [Fintype κ]

/-- A continuous function on the closed slab in the product of the time interval and the leaf. -/
theorem slab_product {W : Type*} [TopologicalSpace W] {f : ChartPoint → W}
    (hf : ContinuousOn f (slab s)) :
    Continuous fun z : Icc 0 s × ChartSpace => f (z.1.val,z.2) :=
  hf.comp_continuous (f := fun z : Icc 0 s × ChartSpace => ((z.1.val,z.2) : ChartPoint))
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    fun z => ⟨z.1.property,mem_univ _⟩

/-- The square sum of the scalar gradient lengths of the components. -/
theorem length_labels {B : Form ChartSpace} (hB : Positive B)
    (U : ChartSpace →L[ℝ] EuclideanSpace ℝ κ) :
    length B U = √(∑ a, length B ((EuclideanSpace.proj (𝕜 := ℝ) a).comp U) ^ 2) := by
  obtain ⟨b,hb⟩ := hB.exists_frame
  simp only [hB.length_sq,pair_frame hb]
  rw [length,pair_frame hb,Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [PiLp.inner_apply]
  rfl

namespace Fields

variable (B : Fields s)

/-! ### Definitions -/

/-- The gradient size `‖dφ‖_{2,t}` of a scalar test on the leaf at the time `t`. -/
def gradSize (t : ℝ) (φ : ChartSpace → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => length (B.g (t,x)) (fderiv ℝ φ x)) 2 (B.leaf t)

/-- The size `‖DΨ‖_{2,t}` of the componentwise differential of a test with finitely many
components, with the square sum over the labels. -/
def testSize (t : ℝ) (Ψ : ChartSpace → EuclideanSpace ℝ κ) : ℝ≥0∞ :=
  eLpNorm (fun x => √(∑ a, length (B.g (t,x)) (fderiv ℝ (fun y => Ψ y a) x) ^ 2)) 2 (B.leaf t)

/-- The dual norm `‖Z(t)‖_{*,t}` of a finite array, with values in `[0,∞]`. -/
def arrayDual (t : ℝ) (Z : κ → ChartPoint → ℝ) : ℝ≥0∞ :=
  ⨆ (Ψ : Test (EuclideanSpace ℝ κ)) (_ : B.testSize t Ψ ≤ 1),
    ENNReal.ofReal |∫ x, ∑ a, Z a (t,x) * Ψ x a ∂B.leaf t|

variable {B}

/-! ### The leaves as metrics on Euclidean space -/

section Leaves

variable (H : B.MetricFamily)
include H

theorem MetricFamily.positive_at {z : ChartPoint} (hz : z ∈ slab s) : Positive (B.g z) :=
  ⟨H.symmetric z hz,H.positive hz⟩

theorem MetricFamily.metric_continuous :
    Continuous fun z : Icc 0 s × ChartSpace => B.g (z.1.val,z.2) :=
  slab_product (regular H.smooth).continuousOn

theorem MetricFamily.product_positive (t : Icc 0 s) (x : ChartSpace) : Positive (B.g (t.val,x)) :=
  H.positive_at ⟨t.property,mem_univ _⟩

/-- The metric of the leaf at a time in the closed interval. -/
def MetricFamily.leafAt (ht : t ∈ Icc 0 s) : LeafMetric :=
  metricAt (G := fun (t : Icc 0 s) x => B.g (t.val,x)) H.metric_continuous H.product_positive ⟨t,ht⟩

omit H in
theorem MetricFamily.leafAt_metric (H : B.MetricFamily) (ht : t ∈ Icc 0 s) :
    (H.leafAt ht).G = fun x => B.g (t,x) := rfl

theorem MetricFamily.leafVolume_eq (ht : t ∈ Icc 0 s) :
    leafVolume (fun x => B.g (t,x)) = B.leaf t := by
  have h (x : ChartSpace) : Restart.Completed.density (B.g (t,x)) = B.density (t,x) := by
    have hd := det_pos (H.positive_at (z := (t,x)) ⟨ht,mem_univ _⟩)
    have hm : gram (B.g (t,x)) (axes 3) =
        Matrix.of fun i j : Fin 3 => B.g (t,x) (axis i) (axis j) := by
      ext i j
      rw [Chart.gram_apply,Restart.Completed.axes_apply,Restart.Completed.axes_apply]
      rfl
    change √|(gram (B.g (t,x)) (axes 3)).det| = _
    rw [abs_of_pos hd,hm]
    rfl
  exact congrArg (volume : Measure ChartSpace).withDensity
    (funext fun x => congrArg ENNReal.ofReal (h x))

theorem MetricFamily.gradSize_eq (ht : t ∈ Icc 0 s) (φ : ChartSpace → ℝ) :
    B.gradSize t φ = testNorm (fun x => B.g (t,x)) φ := by
  rw [gradSize,testNorm,H.leafVolume_eq ht]

theorem MetricFamily.testSize_eq (ht : t ∈ Icc 0 s) (Ψ : Test (EuclideanSpace ℝ κ)) :
    B.testSize t Ψ = testNorm (fun x => B.g (t,x)) Ψ := by
  rw [testSize,testNorm,H.leafVolume_eq ht]
  refine congrArg (fun f => eLpNorm f 2 (B.leaf t)) (funext fun x => ?_)
  rw [length_labels (H.positive_at (z := (t,x)) ⟨ht,mem_univ _⟩)]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  have h : fderiv ℝ (fun y => Ψ y a) x =
      (EuclideanSpace.proj (𝕜 := ℝ) a).comp (fderiv ℝ Ψ x) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp x
      (Ψ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
  rw [h]

theorem MetricFamily.integral_labels (ht : t ∈ Icc 0 s) (Z : κ → ChartPoint → ℝ)
    (Ψ : ChartSpace → EuclideanSpace ℝ κ) : ∫ x, ∑ a, Z a (t,x) * Ψ x a ∂B.leaf t =
      action (fun x => B.g (t,x)) (fun x => WithLp.toLp 2 fun a => Z a (t,x)) Ψ := by
  rw [action,H.leafVolume_eq ht]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change _ = ⟪WithLp.toLp 2 fun a => Z a (t,x),Ψ x⟫
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- The norm of a test in the gradient completion is its gradient size. -/
theorem MetricFamily.completion_norm (ht : t ∈ Icc 0 s) (Ψ : Test (EuclideanSpace ℝ κ)) :
    ‖toCompletion _ (H.leafAt ht) Ψ‖ₑ = B.testSize t Ψ :=
  (enorm_toCompletion (H.leafAt ht) Ψ).trans (H.testSize_eq ht Ψ).symm

theorem MetricFamily.arrayDual_eq (ht : t ∈ Icc 0 s) (Z : κ → ChartPoint → ℝ) :
    B.arrayDual t Z =
      dualNorm (fun x => B.g (t,x)) (fun x => WithLp.toLp 2 fun a => Z a (t,x)) := by
  simp only [arrayDual,dualNorm,H.testSize_eq ht,H.integral_labels ht]

end Leaves

/-! ### The dual norm of an array -/

section Array

variable (H : B.MetricFamily) {Z : κ → ChartPoint → ℝ} (hZ : ∀ a, ContinuousOn (Z a) (slab s))
include H hZ

omit H [Fintype κ] in
theorem array_continuous :
    Continuous fun z : Icc 0 s × ChartSpace => WithLp.toLp 2 fun a => Z a (z.1.val,z.2) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => slab_product (hZ a))

omit H [Fintype κ] in
theorem array_slice (ht : t ∈ Icc 0 s) :
    Continuous fun x : ChartSpace => WithLp.toLp 2 fun a => Z a (t,x) :=
  (array_continuous hZ).comp (by fun_prop : Continuous fun x : ChartSpace => ((⟨t,ht⟩ : Icc 0 s),x))

theorem MetricFamily.arrayDual_lower :
    LowerSemicontinuousOn (fun t => B.arrayDual t Z) (Icc 0 s) := by
  refine lowerSemicontinuous_restrict_iff.mp ?_
  have h : (Icc 0 s).restrict (fun t => B.arrayDual t Z) = fun t : Icc 0 s =>
      dualNorm (fun x => B.g (t.val,x)) fun x => WithLp.toLp 2 fun a => Z a (t.val,x) :=
    funext fun t => H.arrayDual_eq t.property Z
  rw [h]
  exact dualNorm_lower (G := fun (t : Icc 0 s) x => B.g (t.val,x))
    (Z := fun (t : Icc 0 s) x => WithLp.toLp 2 fun a => Z a (t.val,x))
    H.metric_continuous H.product_positive (array_continuous hZ)

theorem MetricFamily.arrayDual_measurable : Measurable fun t : Icc 0 s => B.arrayDual t Z :=
  (lowerSemicontinuous_restrict_iff.mpr (H.arrayDual_lower hZ)).measurable

theorem MetricFamily.arrayDual_aemeasurable :
    AEMeasurable (fun t => B.arrayDual t Z) (volume.restrict (Icc 0 s)) :=
  (aemeasurable_restrict_iff_comap_subtype measurableSet_Icc).mpr
    (H.arrayDual_measurable hZ).aemeasurable

/-- `st:fd171-2:array-dual`. -/
theorem MetricFamily.array_dual :
    LowerSemicontinuousOn (fun t => B.arrayDual t Z) (Icc 0 s) ∧
      (Measurable fun t : Icc 0 s => B.arrayDual t Z) ∧
      ∀ (t : ℝ) (ht : t ∈ Icc 0 s), B.arrayDual t Z < ⊤ →
        ∃ L : GradientCompletion (EuclideanSpace ℝ κ) (H.leafAt ht) →L[ℝ] ℝ,
          (∀ Ψ : Test (EuclideanSpace ℝ κ), L (toCompletion _ (H.leafAt ht) Ψ) =
            ∫ x, ∑ a, Z a (t,x) * Ψ x a ∂B.leaf t) ∧ ‖L‖ₑ = B.arrayDual t Z ∧
          ∀ L' : GradientCompletion (EuclideanSpace ℝ κ) (H.leafAt ht) →L[ℝ] ℝ,
            (∀ Ψ : Test (EuclideanSpace ℝ κ), L' (toCompletion _ (H.leafAt ht) Ψ) =
              ∫ x, ∑ a, Z a (t,x) * Ψ x a ∂B.leaf t) → L' = L := by
  refine ⟨H.arrayDual_lower hZ,H.arrayDual_measurable hZ,fun t ht hf => ?_⟩
  simp only [H.integral_labels ht]
  rw [H.arrayDual_eq ht] at hf ⊢
  exact completion_extension (H.leafAt ht) (array_slice hZ ht) hf

end Array

end Fields

end Curvature.Optical.Lapse
