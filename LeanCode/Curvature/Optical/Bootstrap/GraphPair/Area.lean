import Curvature.Optical.Bootstrap.GraphSource.Four
import Curvature.Optical.Massive.Graph.Perturbation.ZeroOrder

/-!
# Time variation of the area pairing

In step 3 of `st:fd113-1:graph-pair`, freeze the two parallel
vectors at the time of evaluation. The derivative of the area
form on these fixed vectors gives the logarithmic derivative of J.
The L⁴ bound for K then controls the density term in the pairing
with a first-order Sobolev test, uniformly through both caps.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical

open Sharp (X Cutoff)
open Sharp.Frame (basis)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem Hodge.Setting.J_time {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (H : Hodge.Setting s E M) {z : ℝ × X} (hz : z ∈ ClosedData.cylinder 0 s X) :
    HasDerivWithinAt (fun r => H.J (r,z.2)) (H.J z * H.tr H.K z) (Icc 0 s) z.1 := by
  let e := H.e z.1 z.2
  have hc : H.J z * basis.det ![e 0,e 1] = 1 :=
    (H.areaForm_apply z _ _).symm.trans (H.area_frame hz)
  have he (i j : Fin 2) : H.γ z (e i) (e j) = if i = j then 1 else 0 := H.ortho hz i j
  have hd := (H.area_derivative hz (e 0) (e 1)).mul_const (H.J z)
  refine (hd.congr_of_mem ?_ hz.1).congr_deriv ?_
  · intro r _
    change H.J (r,z.2) = H.areaForm (r,z.2) (e 0) (e 1) * H.J z
    rw [H.areaForm_apply,mul_assoc,mul_comm _ (H.J z),hc,mul_one]
  rw [H.area_columns hz,H.area_columns hz,H.tr_eq hz (H.ortho hz),Fin.sum_univ_two]
  simp only [← show e = H.e z.1 z.2 from rfl,he,if_pos,zero_ne_one,one_ne_zero,
    if_false,mul_one,mul_zero,one_mul,zero_mul,sub_zero,H.P.A_apply (H.on_face hz)]
  exact mul_comm _ _

namespace Bootstrap.GraphPair

open Massive (W₁)
open Massive.FaceTraces
open Massive.Correction.Bilinear (second_list)
open Sobolev (L2Class Hs)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)

def areaRate (z : PlaneEvent) := A.setting.J z * A.setting.tr A.setting.K z

theorem areaRate_smooth : ContDiffOn ℝ ∞ (areaRate A) (Planar.strip s) := by
  refine (A.setting.J_smooth.mul (A.setting.n_smooth.mul A.setting.τ_smooth)).congr ?_
  intro z hz
  rw [areaRate,A.setting.tr_K hz]

theorem areaRate_continuous : ContinuousOn (areaRate A) (Planar.strip s) :=
  (areaRate_smooth A).continuousOn

theorem J_deriv (t : Time s) (x : X) :
    HasDerivWithinAt (fun r => A.setting.J (r,x)) (areaRate A (t,x)) (Icc 0 s) t :=
  A.setting.J_time (z := (t,x)) (ClosedData.mem t.property)

theorem areaRate_le {z : PlaneEvent} (hz : z ∈ Planar.strip s) :
    ‖areaRate A z‖ ≤ 2 * K₀ * ‖A.setting.list A.setting.K z‖ := by
  have he (i : Fin 2) : ‖CutTrace.second A.setting A.setting.K i i z‖ ≤
      ‖A.setting.list A.setting.K z‖ := by
    rw [← second_list]
    exact PiLp.norm_apply_le _ _
  rw [areaRate,norm_mul,Real.norm_of_nonneg (A.setting.J_pos hz).le,
    A.setting.tr_eq hz (A.setting.ortho hz),Fin.sum_univ_two,mul_comm 2,mul_assoc,two_mul]
  exact mul_le_mul (A.density hz).2 ((norm_add_le _ _).trans (add_le_add (he 0) (he 1)))
    (norm_nonneg _) (zero_le_one.trans A.input.one)

def areaFactor (K₀ : ℝ) := 2 * K₀ * (Inputs.cost * Low.flat K₀ 2)

theorem areaFactor_nonneg (hK : 1 ≤ K₀) : 0 ≤ areaFactor K₀ :=
  mul_nonneg (by positivity) (mul_nonneg (zero_le_one.trans Inputs.cost_one) (Low.flat_pos _ _).le)

theorem areaRate_four (t : Time s) :
    eLpNorm (fun x => areaRate A (t,x)) 4 volume ≤ ENNReal.ofReal (areaFactor K₀) := by
  have hk := zero_le_one.trans A.input.one
  have he (x : X) := areaRate_le A (z := (t,x)) (ClosedData.mem t.property)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall he) 4).trans
    ((mul_le_mul_right (GraphSource.K_bound A t) _).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity),← mul_assoc Inputs.cost,← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (areaFactor_nonneg A.input.one)
    A.input.size.2)

def areaCost (K₀ : ℝ) := areaFactor K₀ * Sharp.PlaneSobolev.C (1/2)

theorem areaCost_nonneg (hK : 1 ≤ K₀) : 0 ≤ areaCost K₀ :=
  mul_nonneg (areaFactor_nonneg hK) (Sharp.PlaneSobolev.C_pos Sharp.PlaneSobolev.half_range).le

theorem area_product (t : Time s) (φ : Hs 1 2 W₁) :
    ∃ w : L2Class 2 W₁,
      ⇑w =ᵐ[volume] (fun x => areaRate A (t,x) • Hs.physical zero_le_one φ x) ∧
      ‖w‖ ≤ areaCost K₀ * ‖φ‖ := by
  have hc := (CutTrace.smooth_slice (areaRate_smooth A) t.property).continuous
  have hn := areaFactor_nonneg A.input.one
  obtain ⟨w,hw,hb⟩ := Massive.Graph.Perturbation.product (by norm_num : (1:ℝ)/2 ≤ 1) hc hn
    (areaRate_four A t) (ContinuousLinearMap.id ℂ W₁) φ
  refine ⟨w,hw,hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (Sharp.PlaneSobolev.C_pos Sharp.PlaneSobolev.half_range).le ContinuousLinearMap.norm_id_le) hn

private theorem area_pair_ae (t : Time s) (q : L2Class 2 W₁) (φ : Hs 1 2 W₁)
    {w : L2Class 2 W₁}
    (hw : ⇑w =ᵐ[volume] (fun x => areaRate A (t,x) • Hs.physical zero_le_one φ x)) :
    (fun x => ⟪w x,q x⟫_ℂ) =ᵐ[volume]
      (fun x => areaRate A (t,x) • ⟪Hs.physical zero_le_one φ x,q x⟫_ℂ) := by
  filter_upwards [hw] with x hx
  rw [hx,← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,Complex.real_smul]

theorem area_integrable (t : Time s) (q : L2Class 2 W₁) (φ : Hs 1 2 W₁) :
    Integrable (fun x => areaRate A (t,x) • ⟪Hs.physical zero_le_one φ x,q x⟫_ℂ) volume := by
  obtain ⟨w,hw,_⟩ := area_product A t φ
  exact (L2.integrable_inner (𝕜 := ℂ) w q).congr (area_pair_ae A t q φ hw)

theorem area_bound (t : Time s) (q : L2Class 2 W₁) (φ : Hs 1 2 W₁) :
    ‖∫ x, areaRate A (t,x) • ⟪Hs.physical zero_le_one φ x,q x⟫_ℂ‖ ≤
      areaCost K₀ * ‖q‖ * ‖φ‖ := by
  obtain ⟨w,hw,hb⟩ := area_product A t φ
  have he := (L2.inner_def (𝕜 := ℂ) w q).trans (integral_congr_ae (area_pair_ae A t q φ hw))
  rw [← he,mul_right_comm]
  exact (norm_inner_le_norm w q).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

end Bootstrap.GraphPair
end Curvature.Optical
