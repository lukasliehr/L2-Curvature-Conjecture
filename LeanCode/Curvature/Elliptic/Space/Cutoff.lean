import Curvature.Elliptic.Conventions

/-!
# Second derivatives of the expanding cutoff

The L³ size of each second derivative is exactly its unit-scale size
divided by the radius. This controls its product with an L⁶ field in L².
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology Distributions

namespace Curvature.Elliptic.Truncation

open Sobolev

variable {R : ℝ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def dCut (R : ℝ) (j : Index) (x : Point) := fderiv ℝ (cutoffR R) x (axis j)

def ddCut (R : ℝ) (i j : Index) (x : Point) := fderiv ℝ (dCut R j) x (axis i)

theorem dCut_smooth (R : ℝ) (j : Index) : ContDiff ℝ ∞ (dCut R j) :=
  ((cutoffR_smooth R).fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const

theorem ddCut_continuous (R : ℝ) (i j : Index) : Continuous (ddCut R i j) :=
  ((dCut_smooth R j).continuous_fderiv (by simp)).clm_apply continuous_const

theorem dCut_compact (hR : 0 < R) (j : Index) : HasCompactSupport (dCut R j) :=
  (cutoffR_compact hR).fderiv_apply ℝ (axis j)

theorem ddCut_compact (hR : 0 < R) (i j : Index) : HasCompactSupport (ddCut R i j) :=
  (dCut_compact hR j).fderiv_apply ℝ (axis i)

theorem dCut_scale (R : ℝ) (j : Index) (x : Point) :
    dCut R j x = R⁻¹ • dCut 1 j (R⁻¹ • x) := by
  have he : cutoffR 1 = cutoff := by ext; simp [cutoffR]
  rw [dCut,dCut,he]
  exact congrArg (fun z : Form ℝ ↦ z j) (cutoffR_gradient R x)

theorem ddCut_scale (R : ℝ) (i j : Index) :
    ddCut R i j =
      (R⁻¹ ^ 2) • (ddCut 1 i j ∘ fun x : Point ↦ R⁻¹ • x) := by
  have he : dCut R j = R⁻¹ • (dCut 1 j ∘ fun x : Point ↦ R⁻¹ • x) :=
    funext (dCut_scale R j)
  funext x
  have hh := ((dCut_smooth 1 j).differentiable (by simp) (R⁻¹ • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul R⁻¹)
  have he' : fderiv ℝ (dCut 1 j ∘ fun y : Point ↦ R⁻¹ • y) x =
      (fderiv ℝ (dCut 1 j) (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ Point) := hh.fderiv
  rw [ddCut, he, fderiv_const_smul_field, Pi.smul_apply, he']
  simp [ddCut, sq, mul_assoc]

theorem ddCut_L3 (hR : 0 < R) (i j : Index) :
    eLpNorm (ddCut R i j) 3 volume =
      ENNReal.ofReal R⁻¹ * eLpNorm (ddCut 1 i j) 3 volume := by
  have hg := ddCut_continuous 1 i j
  have hf : Continuous (fun x : Point ↦ R⁻¹ • x) := by fun_prop
  rw [ddCut_scale, eLpNorm_const_smul, ← eLpNorm_map_measure hg.aestronglyMeasurable
    hf.aemeasurable, Measure.map_addHaar_smul volume (inv_ne_zero hR.ne'),
    finrank_euclideanSpace_fin, inv_pow R 3, inv_inv, abs_of_pos (by positivity),
    eLpNorm_smul_measure_of_ne_top (by finiteness), smul_eq_mul, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat,
    ENNReal.ofReal_pow hR.le, show (1 / 3 : ℝ) = (↑(3 : ℕ) : ℝ)⁻¹ by norm_num,
    ENNReal.pow_rpow_inv_natCast (by decide), Real.enorm_of_nonneg (by positivity),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

theorem ddCut_product_limit {f : Field V} (hf : MemLp f 6) (i j : Index) :
    Tendsto (fun R ↦ eLpNorm (ddCut R i j • f) 2 volume) atTop (𝓝 0) := by
  haveI : ENNReal.HolderTriple 3 6 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  have hm : MemLp (ddCut 1 i j) 3 := (ddCut_continuous _ _ _).memLp_of_hasCompactSupport
    (ddCut_compact one_pos _ _)
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [ENNReal.ofReal_zero] at ht
  have h := ENNReal.Tendsto.mul_const (b := eLpNorm (ddCut 1 i j) 3 volume * eLpNorm f 6 volume)
    ht (Or.inr (ENNReal.mul_ne_top hm.2.ne hf.2.ne))
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  apply (eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := 6) hf.1
    (ddCut_continuous _ _ _).aestronglyMeasurable).trans_eq
  rw [ddCut_L3 hR, mul_assoc]
  rfl

end Curvature.Elliptic.Truncation
