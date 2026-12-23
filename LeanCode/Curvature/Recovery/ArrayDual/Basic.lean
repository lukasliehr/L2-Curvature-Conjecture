import Curvature.Geometry.Gram
import Curvature.ProductSlab.SliceNorms
import Curvature.Restart.Completed.Spaces.Volume
import Curvature.Sobolev.Homogeneous.Core

/-!
# The dual gradient norm on one leaf

For `st:fd171-2:array-dual`. A leaf is `ℝ³` with a continuous metric `G` and its volume. The tests
are compact smooth functions with values in a Euclidean space `F`, and `‖DΨ‖₂` is the size of the
componentwise differential. A test of size zero is constant and has compact support, so it is zero.
By rescaling, the supremum of `|∫ ⟨Z,Ψ⟩ dμ|` over the tests with `‖DΨ‖₂ ≤ 1` is the least
`c ∈ [0,∞]` with `|∫ ⟨Z,Ψ⟩ dμ| ≤ c ‖DΨ‖₂` for all tests.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Recovery.ArrayDual

open Chart (Form gram)
open Restart.Completed (Positive axes density inv leafVolume length pair)
open Sobolev (Domain axis)
open Sobolev.Homogeneous (Test)

local notation "X" => Domain 3

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### Continuity of the metric quantities -/

section Continuity

variable {Y : Type*} [TopologicalSpace Y] {g : Y → Form X}

theorem det_pos {B : Form X} (hB : Positive B) : 0 < (gram B (axes 3)).det := by
  refine (gram_det_positive (axes 3) B.toBilinForm hB.symm hB.pos).trans_eq (congrArg Matrix.det ?_)
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply,Chart.gram_apply]
  rfl

theorem density_pos {B : Form X} (hB : Positive B) : 0 < density B :=
  Real.sqrt_pos.mpr (abs_pos.mpr (det_pos hB).ne')

theorem density_continuous (hg : Continuous g) : Continuous fun y => density (g y) :=
  (metricDensity_continuous (EuclideanSpace.basisFun (Fin 3) ℝ)).comp hg

variable (hg : Continuous g) (hp : ∀ y, Positive (g y))
include hg hp

theorem inverse_continuous (i j : Fin 3) : Continuous fun y => inv (g y) i j := by
  have hm : Continuous fun y => gram (g y) (axes 3) := continuous_matrix fun i j => by
    simp only [Chart.gram_apply]
    exact (hg.clm_apply continuous_const).clm_apply continuous_const
  have hi : Continuous fun y => (gram (g y) (axes 3))⁻¹ := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv']
    exact (hm.matrix_det.inv₀ fun y => (det_pos (hp y)).ne').smul hm.matrix_adjugate
  exact hi.matrix_elem i j

theorem pair_continuous {U W : Y → X →L[ℝ] F} (hU : Continuous U) (hW : Continuous W) :
    Continuous fun y => pair (g y) (U y) (W y) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (inverse_continuous hg hp i j).mul
      ((hU.clm_apply continuous_const).inner (hW.clm_apply continuous_const))

theorem length_continuous {U : Y → X →L[ℝ] F} (hU : Continuous U) :
    Continuous fun y => length (g y) (U y) := (pair_continuous hg hp hU hU).sqrt

end Continuity

theorem length_nonneg (B : Form X) (U : X →L[ℝ] F) : 0 ≤ length B U := Real.sqrt_nonneg _

theorem length_smul (B : Form X) (c : ℝ) (U : X →L[ℝ] F) : length B (c • U) = |c| * length B U := by
  have h : pair B (c • U) (c • U) = c ^ 2 * pair B U U := by
    simp only [pair,smul_apply,real_inner_smul_left,real_inner_smul_right,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [length,h,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq_eq_abs,length]

/-! ### Definitions -/

/-- The size `‖DΨ‖₂` of the componentwise differential in the metric and the volume of a leaf. -/
def testNorm (G : X → Form X) (Ψ : X → F) : ℝ≥0∞ :=
  eLpNorm (fun x => length (G x) (fderiv ℝ Ψ x)) 2 (leafVolume G)

/-- The square `‖DΨ‖₂²` as an integral. -/
def testEnergy (G : X → Form X) (Ψ : X → F) : ℝ :=
  ∫ x, pair (G x) (fderiv ℝ Ψ x) (fderiv ℝ Ψ x) ∂leafVolume G

/-- The pairing `∫ ⟨Z,Ψ⟩ dμ` of an array with a test. -/
def action (G : X → Form X) (Z Ψ : X → F) : ℝ := ∫ x, ⟪Z x,Ψ x⟫ ∂leafVolume G

/-- The dual norm `‖Z‖_* = sup |∫ ⟨Z,Ψ⟩ dμ|` over the compact smooth tests with `‖DΨ‖₂ ≤ 1`. -/
def dualNorm (G : X → Form X) (Z : X → F) : ℝ≥0∞ :=
  ⨆ (Ψ : Test F) (_ : testNorm G Ψ ≤ 1), ENNReal.ofReal |action G Z Ψ|

/-- A continuous Riemannian metric on the leaf `ℝ³`. -/
structure LeafMetric where
  G : X → Form X
  continuous : Continuous G
  positive : ∀ x, Positive (G x)

namespace LeafMetric

variable (M : LeafMetric)

instance : IsLocallyFiniteMeasure (leafVolume M.G) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (density_continuous M.continuous)

instance : (leafVolume M.G).IsOpenPosMeasure :=
  ProductSlab.density_open (density_continuous M.continuous) fun x => density_pos (M.positive x)

end LeafMetric

/-! ### Tests on a leaf -/

theorem test_differential (Ψ : Test F) : Continuous (fderiv ℝ Ψ) ∧ HasCompactSupport (fderiv ℝ Ψ) :=
  ⟨Ψ.contDiff.continuous_fderiv (by simp),Ψ.hasCompactSupport.fderiv ℝ⟩

theorem fderiv_test_add (Ψ Φ : Test F) (x : X) :
    fderiv ℝ (Ψ + Φ : Test F) x = fderiv ℝ Ψ x + fderiv ℝ Φ x := by
  rw [FunLike.coe_add]
  exact fderiv_add (Ψ.contDiff.differentiable (by simp) x) (Φ.contDiff.differentiable (by simp) x)

theorem fderiv_test_smul (c : ℝ) (Ψ : Test F) (x : X) :
    fderiv ℝ (c • Ψ : Test F) x = c • fderiv ℝ Ψ x := by
  rw [FunLike.coe_smul]
  exact fderiv_const_smul (Ψ.contDiff.differentiable (by simp) x) c

theorem testNorm_smul (G : X → Form X) (c : ℝ) (Ψ : Test F) :
    testNorm G (c • Ψ : Test F) = ENNReal.ofReal |c| * testNorm G Ψ := by
  have h : (fun x => length (G x) (fderiv ℝ (c • Ψ : Test F) x)) =
      |c| • fun x => length (G x) (fderiv ℝ Ψ x) := funext fun x => by
    rw [fderiv_test_smul,length_smul]
    rfl
  rw [testNorm,h,eLpNorm_const_smul,Real.enorm_eq_ofReal (abs_nonneg c)]
  rfl

theorem action_smul (G : X → Form X) (Z : X → F) (c : ℝ) (Ψ : Test F) :
    action G Z (c • Ψ : Test F) = c * action G Z Ψ := by
  rw [action,action,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change ⟪Z x,(c • Ψ : Test F) x⟫ = c * ⟪Z x,Ψ x⟫
  rw [FunLike.coe_smul,Pi.smul_apply,real_inner_smul_right]

section Leaf

variable (M : LeafMetric) (Ψ Φ : Test F) {Z W : X → F}

theorem form_integrable :
    Integrable (fun x => pair (M.G x) (fderiv ℝ Ψ x) (fderiv ℝ Φ x)) (leafVolume M.G) :=
  (pair_continuous M.continuous M.positive (test_differential Ψ).1
    (test_differential Φ).1).integrable_of_hasCompactSupport
      ((test_differential Ψ).2.mono fun x hx h => hx (by simp [pair,h]))

theorem length_memLp :
    MemLp (fun x => length (M.G x) (fderiv ℝ Ψ x)) 2 (leafVolume M.G) :=
  (length_continuous M.continuous M.positive (test_differential Ψ).1).memLp_of_hasCompactSupport
    ((test_differential Ψ).2.mono fun x hx h => hx (by simp [length,pair,h]))

theorem testNorm_lt_top : testNorm M.G Ψ < ⊤ := (length_memLp M Ψ).2

theorem testEnergy_nonneg : 0 ≤ testEnergy M.G Ψ :=
  integral_nonneg fun x => (M.positive x).pair_nonneg _

theorem testNorm_eq : testNorm M.G Ψ = ENNReal.ofReal √(testEnergy M.G Ψ) := by
  rw [testNorm,(length_memLp M Ψ).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    Real.sqrt_eq_rpow,one_div,ENNReal.toReal_ofNat,testEnergy]
  congr 2
  refine integral_congr_ae (.of_forall fun x => ?_)
  change ‖length (M.G x) (fderiv ℝ Ψ x)‖ ^ (2:ℝ) = _
  rw [Real.rpow_two,Real.norm_eq_abs,sq_abs,(M.positive x).length_sq]

/-- The gradient size is a norm: a test of size zero is constant, with compact support. -/
theorem eq_zero_of_testNorm {Ψ : Test F} (h : testNorm M.G Ψ = 0) : Ψ = 0 := by
  have hc := length_continuous M.continuous M.positive (test_differential Ψ).1
  have h₀ : (fun x => length (M.G x) (fderiv ℝ Ψ x)) = fun _ => 0 :=
    (hc.ae_eq_iff_eq (leafVolume M.G) continuous_const).mp
      ((eLpNorm_eq_zero_iff hc.aestronglyMeasurable two_ne_zero).mp h)
  have hd (x : X) : fderiv ℝ Ψ x = 0 := ((M.positive x).length_eq_zero _).mp (congrFun h₀ x)
  obtain ⟨y,hy⟩ := (ne_univ_iff_exists_notMem _).mp Ψ.hasCompactSupport.isCompact.ne_univ
  exact TestFunction.ext fun x =>
    (is_const_of_fderiv_eq_zero (Ψ.contDiff.differentiable (by simp)) hd x y).trans
      (image_eq_zero_of_notMem_tsupport hy)

theorem action_integrable (hZ : Continuous Z) :
    Integrable (fun x => ⟪Z x,Ψ x⟫) (leafVolume M.G) :=
  (hZ.inner Ψ.continuous).integrable_of_hasCompactSupport
    (Ψ.hasCompactSupport.mono fun x hx h => hx (by simp [h]))

theorem action_add (hZ : Continuous Z) :
    action M.G Z (Ψ + Φ : Test F) = action M.G Z Ψ + action M.G Z Φ := by
  rw [action,action,action,← integral_add (action_integrable M Ψ hZ) (action_integrable M Φ hZ)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change ⟪Z x,(Ψ + Φ : Test F) x⟫ = _
  rw [FunLike.coe_add,Pi.add_apply,inner_add_right]

/-! ### The dual norm -/

theorem le_dualNorm {G : X → Form X} {Ψ : Test F} (h : testNorm G Ψ ≤ 1) :
    ENNReal.ofReal |action G Z Ψ| ≤ dualNorm G Z :=
  le_iSup₂ (f := fun (Ψ : Test F) (_ : testNorm G Ψ ≤ 1) => ENNReal.ofReal |action G Z Ψ|) Ψ h

/-- Rescaling of the tests, also for an infinite dual norm and for the zero test. -/
theorem action_le : ENNReal.ofReal |action M.G Z Ψ| ≤ dualNorm M.G Z * testNorm M.G Ψ := by
  by_cases h₀ : testNorm M.G Ψ = 0
  · rw [eq_zero_of_testNorm M h₀]
    simp [action]
  have ht : testNorm M.G Ψ ≠ ⊤ := (testNorm_lt_top M Ψ).ne
  have ha : 0 < (testNorm M.G Ψ).toReal := ENNReal.toReal_pos h₀ ht
  have hi : 0 < (testNorm M.G Ψ).toReal⁻¹ := inv_pos.mpr ha
  have hs : testNorm M.G ((testNorm M.G Ψ).toReal⁻¹ • Ψ : Test F) ≤ 1 := by
    rw [testNorm_smul,abs_of_pos hi]
    nth_rewrite 2 [← ENNReal.ofReal_toReal ht]
    rw [← ENNReal.ofReal_mul hi.le,inv_mul_cancel₀ ha.ne',ENNReal.ofReal_one]
  have h := le_dualNorm (Z := Z) hs
  rw [action_smul,abs_mul,abs_of_pos hi] at h
  calc ENNReal.ofReal |action M.G Z Ψ| =
      ENNReal.ofReal ((testNorm M.G Ψ).toReal⁻¹ * |action M.G Z Ψ|) *
        ENNReal.ofReal (testNorm M.G Ψ).toReal := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hi.le (abs_nonneg _))]
        congr 1
        field_simp
    _ ≤ dualNorm M.G Z * testNorm M.G Ψ := by
        rw [ENNReal.ofReal_toReal ht]
        gcongr

/-- The dual norm is the least constant in the test inequality. -/
theorem dualNorm_le_iff {c : ℝ≥0∞} : dualNorm M.G Z ≤ c ↔
    ∀ Ψ : Test F, ENNReal.ofReal |action M.G Z Ψ| ≤ c * testNorm M.G Ψ := by
  refine ⟨fun h Ψ => (action_le M Ψ).trans (by gcongr),fun h => iSup₂_le fun Ψ hΨ => ?_⟩
  calc ENNReal.ofReal |action M.G Z Ψ| ≤ c * testNorm M.G Ψ := h Ψ
    _ ≤ c * 1 := by gcongr
    _ = c := mul_one c

theorem dualNorm_add_le (hZ : Continuous Z) (hW : Continuous W) :
    dualNorm M.G (fun x => Z x + W x) ≤ dualNorm M.G Z + dualNorm M.G W := by
  refine iSup₂_le fun Ψ hΨ => ?_
  have h : action M.G (fun x => Z x + W x) Ψ = action M.G Z Ψ + action M.G W Ψ := by
    simp only [action,inner_add_left]
    exact integral_add (action_integrable M Ψ hZ) (action_integrable M Ψ hW)
  rw [h]
  refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact add_le_add (le_dualNorm hΨ) (le_dualNorm hΨ)

theorem dualNorm_smul (G : X → Form X) (c : ℝ) (Z : X → F) :
    dualNorm G (fun x => c • Z x) = ENNReal.ofReal |c| * dualNorm G Z := by
  simp only [dualNorm,ENNReal.mul_iSup]
  refine iSup_congr fun Ψ => iSup_congr fun _ => ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg c),← abs_mul]
  simp only [action,real_inner_smul_left,integral_const_mul]

theorem dualNorm_zero (G : X → Form X) : dualNorm G (fun _ => (0:F)) = 0 := by
  simp [dualNorm,action]

theorem dualNorm_sum_le {κ : Type*} (s : Finset κ) {Z : κ → X → F} (hZ : ∀ k, Continuous (Z k)) :
    dualNorm M.G (fun x => ∑ k ∈ s, Z k x) ≤ ∑ k ∈ s, dualNorm M.G (Z k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dualNorm_zero]
  | insert k s hk h =>
    simp only [Finset.sum_insert hk]
    exact (dualNorm_add_le M (hZ k) (continuous_finsetSum _ fun k _ => hZ k)).trans
      (add_le_add le_rfl h)

end Leaf

end Curvature.Recovery.ArrayDual
