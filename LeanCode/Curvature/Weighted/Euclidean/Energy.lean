import Curvature.Weighted.EllipticNorms
import Curvature.Calculus.OriginHardy
import Curvature.Elliptic.QuotientEnergy.Global

/-!
# Energy inverse at the central weight

Part 3, `sc:weighted-elliptic:euclidean`. Apply Hardy on the actual
homogeneous space. Pair the source multiplied by w with the test
divided by w, and use the Riesz isometry in the gradient norm.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Euclidean

open Sobolev Sobolev.Homogeneous Elliptic.QuotientEnergy


abbrev Energy := DotH1 ℝ ℝ

def Equation (G : X → X) (f : X → ℝ) : Prop :=
  ∀ φ : Test ℝ, (∫ x, ⟪G x,classicalGradient φ x⟫) = -(∫ x, f x * φ x)

theorem weighted_energy (u : Energy) :
    MemLp (radialQuotient u.value) 2 volume ∧ n₂ (radialQuotient u.value) ≤ 2 * ‖u‖ := by
  obtain ⟨hm,hb⟩ := radial_hardy u.weak (Lp.memLp _) (Lp.memLp _)
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness)
    (Lp.eLpNorm_ne_top u.gradient)) hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat,← Lp.norm_def,u.norm_gradient] at he
  exact ⟨hm,he⟩

private def inclusionLinear : Energy →ₗ[ℝ] L2Class 3 ℝ where
  toFun u := (weighted_energy u).1.toLp _
  map_add' u v := by
    apply Lp.ext
    apply (weighted_energy (u + v)).1.coeFn_toLp.trans
    apply EventuallyEq.trans _ (Lp.coeFn_add _ _).symm
    apply EventuallyEq.trans _ (((weighted_energy u).1.coeFn_toLp.symm).add
      (weighted_energy v).1.coeFn_toLp.symm)
    have he : ⇑(u+v).value =ᵐ[volume] ⇑u.value + ⇑v.value := Lp.coeFn_add u.value v.value
    filter_upwards [he] with x hx
    simp only [radialQuotient,Pi.add_apply,hx,smul_add]
  map_smul' c u := by
    apply Lp.ext
    apply (weighted_energy (c • u)).1.coeFn_toLp.trans
    apply EventuallyEq.trans _ (Lp.coeFn_smul c _).symm
    apply EventuallyEq.trans _ ((weighted_energy u).1.coeFn_toLp.symm.const_smul c)
    have he : ⇑(c • u).value =ᵐ[volume] c • ⇑u.value := Lp.coeFn_smul c u.value
    filter_upwards [he] with x hx
    simp only [radialQuotient,Pi.smul_apply,hx,smul_comm c]

private theorem inclusion_bound (u : Energy) : ‖inclusionLinear u‖ ≤ 2 * ‖u‖ := by
  change ‖(weighted_energy u).1.toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  exact (weighted_energy u).2

def inclusion : Energy →L[ℝ] L2Class 3 ℝ := inclusionLinear.mkContinuous 2 inclusion_bound

theorem inclusion_ae (u : Energy) :
    ⇑(inclusion u) =ᵐ[volume] radialQuotient u.value :=
  (weighted_energy u).1.coeFn_toLp

variable {f : X → ℝ}

theorem source_memLp (hf : MemLp (weight • f) 2 volume) : MemLp f 2 volume := by
  have he : f = (fun x => (weight x)⁻¹) • (weight • f) := by
    funext x
    exact (inv_smul_smul₀ (weight_pos x).ne' (f x)).symm
  have hc := weight_smooth.continuous.inv₀ (fun x => (weight_pos x).ne')
  refine hf.of_le (he.symm ▸ (hc.aestronglyMeasurable.smul hf.1)) (.of_forall fun x => ?_)
  change ‖f x‖ ≤ ‖weight x • f x‖
  rw [norm_smul,Real.norm_of_nonneg (weight_pos x).le]
  exact le_mul_of_one_le_left (norm_nonneg _) (weight_ge_one x)

def testEnergy (φ : Test ℝ) : Energy := equivalence ℝ ℝ (ι ℝ φ)

theorem test_energy_gradient (φ : Test ℝ) :
    ⇑(testEnergy φ).gradient =ᵐ[volume] classicalGradient φ := by
  unfold testEnergy DotH1.gradient
  rw [show toCompletion ℝ ℝ (equivalence ℝ ℝ (ι ℝ φ)) = ι ℝ φ from
    (equivalence ℝ ℝ).symm_apply_apply _]
  exact testGradient_ae ℝ φ

theorem energy_solution (hf : MemLp (weight • f) 2 volume) :
    ∃ u : Energy, Equation u.gradient f ∧ ‖u‖ ≤ 2 * n₂ (weight • f) := by
  let w := hf.toLp _
  let ℓ : StrongDual ℝ Energy := -(innerSL ℝ w).comp inclusion
  have hb : ‖ℓ‖ ≤ 2 * n₂ (weight • f) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (n₂_nonneg _))
    intro u
    change ‖-⟪w,inclusion u⟫‖ ≤ _
    rw [norm_neg]
    apply (norm_inner_le_norm _ _).trans
    have hw : ‖w‖ = n₂ (weight • f) := Lp.norm_toLp _ hf
    rw [hw,mul_comm (2:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (inclusion_bound u) (n₂_nonneg _)
  obtain ⟨_,_,hn,hid,_⟩ := Elliptic.riesz_isometry ℓ
  let u := (InnerProductSpace.toDual ℝ Energy).symm ℓ
  refine ⟨u,fun φ => ?_,hn.trans_le hb⟩
  have he : ⟪u.gradient,(testEnergy φ).gradient⟫ = -⟪w,inclusion (testEnergy φ)⟫ :=
    (hid (testEnergy φ)).symm
  rw [L2.inner_def,L2.inner_def] at he
  have ht : ⇑(testEnergy φ).value =ᵐ[volume] φ := by
    rw [testEnergy,DotH1.value_equivalence,J_ι]
    exact testValue_ae ℝ φ
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [test_energy_gradient φ] with x hx
    rw [hx]
  · apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,inclusion_ae (testEnergy φ),ht] with x hx hz hv
    change ⟪hf.toLp _ x,inclusion (testEnergy φ) x⟫ = _
    rw [hx,hz,radialQuotient,hv,Real.inner_apply]
    change (weight x * f x) * ((weight x)⁻¹ * φ x) = _
    field_simp [(weight_pos x).ne']

end Curvature.Weighted.Euclidean
