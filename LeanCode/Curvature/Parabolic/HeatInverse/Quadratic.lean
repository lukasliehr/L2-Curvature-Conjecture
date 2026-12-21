import Curvature.Heat.TimeProduct.Rule
import Curvature.Parabolic.HeatInverse.Prefix
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Exact energy identity for a bounded operator

In `sc:parabolic:heat-inverse`, the bilinear time rule acts on a real bilinear form taking the real
part of the given Hilbert pairing. This keeps the same formula on
real and complex coefficient spaces.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real
noncomputable section

namespace Curvature.Parabolic.HeatInverse
open Energy (μ Times Square primitive)
set_option backward.isDefEq.respectTransparency false
open Fourier.TimeSlices (length interval_eq)

variable {T : ℝ} {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]

def realPair (A : X →L[𝕜] X) : X →L[ℝ] X →L[ℝ] ℝ := by
  let L : X →ₗ[ℝ] X →L[ℝ] ℝ := {
    toFun := fun x => RCLike.reCLM.comp (((innerSL 𝕜 x).comp A).restrictScalars ℝ)
    map_add' := by
      intro x y
      ext z
      change RCLike.re ⟪x+y,A z⟫_𝕜 = RCLike.re ⟪x,A z⟫_𝕜 + RCLike.re ⟪y,A z⟫_𝕜
      rw [inner_add_left,map_add]
    map_smul' := by
      intro r x
      ext z
      change RCLike.re ⟪r • x,A z⟫_𝕜 = r • RCLike.re ⟪x,A z⟫_𝕜
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜),inner_smul_real_left,RCLike.smul_re,smul_eq_mul] }
  refine L.mkContinuous ‖A‖ fun x => ContinuousLinearMap.opNorm_le_bound _
    (by positivity) fun y => ?_
  change ‖RCLike.re ⟪x,A y⟫_𝕜‖ ≤ _
  exact (RCLike.norm_re_le_norm _).trans ((norm_inner_le_norm ..).trans
    ((mul_le_mul_of_nonneg_left (A.le_opNorm y) (norm_nonneg x)).trans_eq (by ring)))

theorem realPair_apply (A : X →L[𝕜] X) (x y : X) :
    realPair A x y = RCLike.re ⟪x,A y⟫_𝕜 := rfl

variable [CompleteSpace X] {u : ℝ → X} {v w f : Square T X}

theorem energy_formula (A : X →L[𝕜] X)
    (hs : ∀ x y, RCLike.re ⟪x,A y⟫_𝕜 = RCLike.re ⟪y,A x⟫_𝕜)
    (hu : ContinuousOn u (Icc 0 T)) (h₀ : u 0 = 0)
    (hp : ∀ t : Times T, u t.val = primitive v t)
    (hw : ∀ᵐ r ∂μ T, w r = A (u r)) (hf : v + w = f) (t : Times T) :
    RCLike.re ⟪u t.val,A (u t.val)⟫_𝕜 + prefixNorm v t ^ 2 + prefixNorm w t ^ 2 =
      prefixNorm f t ^ 2 := by
  let J := Icc (0:ℝ) t.val
  have hsub : J ⊆ Icc 0 T := Icc_subset_Icc_right t.property.2
  have hv : Integrable v (length 0 t.val) :=
    (Energy.integrable v).mono_measure (Energy.measure_le t)
  have he (r) (hr : r ∈ J) : u r = u 0 + ∫ s in (0:ℝ)..r, v s := by
    rw [h₀,zero_add]
    exact (hp ⟨r,hsub hr⟩).trans (Energy.primitive_eq v _)
  have h := Heat.time_product (realPair A) t.property.1 hv (hu.mono hsub) he
  let q := fun r => RCLike.re ⟪v r,A (u r)⟫_𝕜
  have hi : Integrable q (μ t.val) := Heat.time_test_integrable (realPair A) hv (hu.mono hsub)
  have hq : RCLike.re ⟪u t.val,A (u t.val)⟫_𝕜 = ∫ s, 2 * q s ∂μ t.val := by
    have hz : (fun r => realPair A (u r) (v r)) = q :=
      funext fun r => hs (u r) (v r)
    rw [h₀,map_zero,sub_zero,hz,
      interval_eq t.property.1,interval_eq t.property.1] at h
    rw [integral_const_mul,two_mul]
    exact h
  have hi₁ := (memLp_two_iff_integrable_sq_norm (prefix_mem v t).1).mp (prefix_mem v t)
  have hi₂ := (memLp_two_iff_integrable_sq_norm (prefix_mem w t).1).mp (prefix_mem w t)
  rw [hq,prefix_sq,prefix_sq,prefix_sq,add_comm (∫ s, 2*q s ∂μ t.val),
    ← integral_add hi₁ (hi.const_mul 2),← integral_add (hi₁.fun_add (hi.const_mul 2)) hi₂]
  refine integral_congr_ae ?_
  filter_upwards [hw.filter_mono (ae_mono (Energy.measure_le t)),
    (Lp.coeFn_add v w).filter_mono (ae_mono (Energy.measure_le t))]
    with r hr hvr
  simp only [← hf,hvr,Pi.add_apply,norm_add_sq (𝕜 := 𝕜),hr,q]

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
theorem energy_bounds (hT : 0 < T) (A : X →L[𝕜] X)
    (hn : ∀ x, 0 ≤ RCLike.re ⟪x,A x⟫_𝕜)
    (he : ∀ t : Times T, RCLike.re ⟪u t.val,A (u t.val)⟫_𝕜 + prefixNorm v t ^ 2 +
      prefixNorm w t ^ 2 = prefixNorm f t ^ 2) :
    ‖v‖ ≤ ‖f‖ ∧ ‖w‖ ≤ ‖f‖ ∧
      ∀ t : Times T, RCLike.re ⟪u t.val,A (u t.val)⟫_𝕜 ≤ ‖f‖ ^ 2 := by
  have hb (t : Times T) := (he t).trans_le
    (pow_le_pow_left₀ (prefix_nonneg f t) (prefix_le f t) 2)
  have h := hb ⟨T,right_mem_Icc.mpr hT.le⟩
  rw [prefix_end v hT,prefix_end w hT] at h
  refine ⟨le_of_sq_le_sq ?_ (norm_nonneg _),le_of_sq_le_sq ?_ (norm_nonneg _),fun t => ?_⟩
  · exact (le_add_of_nonneg_left (hn _)).trans
      ((le_add_of_nonneg_right (sq_nonneg _)).trans h)
  · exact (le_add_of_nonneg_left (add_nonneg (hn _) (sq_nonneg _))).trans h
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (hb t))

end Curvature.Parabolic.HeatInverse
