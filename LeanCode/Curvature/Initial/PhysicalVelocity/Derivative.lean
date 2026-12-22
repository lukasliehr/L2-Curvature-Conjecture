import Curvature.Initial.PhysicalVelocity.State

/-!
# Normalizing the velocity derivative

For `st:physical-metric:word-transfer:estimate`, the spatial
derivative of the state is multiplied by the small size before
dividing by the weight. On the zero set of the weight the scaled
derivative vanishes identically.
-/

open Filter MeasureTheory Set Metric
open scoped Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.PhysicalVelocity
open Angular (Sphere Space)
open Parabolic.Graph (Field)
open Inversion (Seed Sign G q p)
open Sobolev (axis)

def ratio (g h : Field) (x : Space) := d g h / weight g h x

def matrixRate (g h : Field) (x : Space) (i : I) :=
  ratio g h x • fderiv ℝ (matrices g h) x (axis i)

def change (g h : Field) (u : Seed) (σ : Sign) (x : Space) (i : I) (w : Sphere) : State :=
  (matrixRate g h x i,ratio g h x • dq u σ x w i)

def slope (s : State × State) := fderiv ℝ coeff s.1 s.2

theorem slope_smooth {s : State × State} (h : valid s.1) : ContDiffAt ℝ ∞ slope s :=
  (((coeff_smooth h).fderiv_right (m := ∞) (by simp)).comp s contDiffAt_fst).clm_apply
    contDiffAt_snd

private theorem scale_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} {t : ℝ} (h : ‖t • v‖ ≤ 0) : t • v = 0 := norm_le_zero_iff.mp h

variable {g h : Field} {u : Seed} {σ : Sign} {x : Space}

theorem ratio_nonneg (g h : Field) (x : Space) : 0 ≤ ratio g h x :=
  div_nonneg (d_nonneg _ _) (weight_nonneg _ _ _)

theorem ratio_le (g h : Field) (hx : ‖x‖ ≤ 3/2) : ratio g h x ≤ 1 :=
  div_le_one_of_le₀ (weight_inside g h hx) (weight_nonneg _ _ _)

namespace Input
variable (D : Input g h u)
include D

theorem flat_q (σ : Sign) (hx : 3/2 < ‖x‖) (w : Sphere) : q u σ (x,w) = w.val := by
  have he : (fun y => p u σ (y,w)) =ᶠ[𝓝 x] fun y => ⟪y,w.val⟫ :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono
      fun _ hy => Inversion.p_exterior D.data σ hy.le w
  apply ext_inner_right ℝ
  intro v
  rw [q,Optical.NormalData.column_apply]
  change fderiv ℝ (fun y => p u σ (y,w)) x v = _
  rw [he.fderiv_eq,show (fun y => ⟪y,w.val⟫) = innerSL ℝ w.val from
    funext fun _ => real_inner_comm _ _,ContinuousLinearMap.fderiv,innerSL_apply_apply]

theorem flat_dq (σ : Sign) (hx : 3/2 < ‖x‖) (w : Sphere) (i : I) : dq u σ x w i = 0 := by
  have he : (fun y => q u σ (y,w)) =ᶠ[𝓝 x] fun _ => w.val :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ hy => D.flat_q σ hy w
  rw [dq,he.fderiv_eq]
  simp

theorem matrix_rate_bound (x : Space) (i : I) :
    ‖d g h • fderiv ℝ (matrices g h) x (axis i)‖ ≤ weight g h x := by
  have hg := (D.data.physical.inverse.smooth.differentiable (by simp) x).hasFDerivAt
  have hh := (D.data.background.inverse.smooth.differentiable (by simp) x).hasFDerivAt
  have he := hg.prodMk (hh.prodMk ((hg.sub hh).const_smul (d g h)⁻¹))
  let V := fderiv ℝ (G g) x (axis i)
  let W := fderiv ℝ (G h) x (axis i)
  have he' : fderiv ℝ (matrices g h) x (axis i) = (V,W,(d g h)⁻¹ • (V-W)) :=
    DFunLike.congr_fun he.fderiv (axis i)
  have hw : ‖V‖ + ‖W‖ ≤ weight g h x := gradients g h x i
  have hd : d g h ≤ 1 := D.d_le.trans (by norm_num)
  rw [he']
  change ‖(d g h • V,d g h • W,d g h • (d g h)⁻¹ • (V-W))‖ ≤ _
  refine max_le ?_ (max_le ?_ ?_)
  · rw [norm_smul,Real.norm_of_nonneg (d_nonneg _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans hw)
  · rw [norm_smul,Real.norm_of_nonneg (d_nonneg _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans
      ((le_add_of_nonneg_left (norm_nonneg _)).trans hw)
  change ‖d g h • (d g h)⁻¹ • (V-W)‖ ≤ weight g h x
  by_cases hz : d g h = 0
  · rw [hz,zero_smul,norm_zero]; exact weight_nonneg _ _ _
  rw [smul_inv_smul₀ hz]
  exact (norm_sub_le ..).trans hw

theorem matrixRate_bound (x : Space) (i : I) : ‖matrixRate g h x i‖ ≤ 1 := by
  rw [matrixRate,ratio,div_eq_inv_mul,← smul_smul,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (weight_nonneg _ _ _))]
  exact inv_mul_le_one_of_le₀ (D.matrix_rate_bound x i) (weight_nonneg _ _ _)

theorem change_eq (σ : Sign) (x : Space) (i : I) (w : Sphere) :
    weight g h x • change g h u σ x i w = d g h • fderiv ℝ (state g h u σ w) x (axis i) := by
  have hd := (D.matrices_smooth.differentiable (by simp) x).hasFDerivAt.prodMk
    ((Differentiate.slice (Inversion.q_smooth D.data σ) w).differentiable (by simp) x).hasFDerivAt
  have he : fderiv ℝ (state g h u σ w) x (axis i) =
      (fderiv ℝ (matrices g h) x (axis i),dq u σ x w i) :=
    DFunLike.congr_fun hd.fderiv (axis i)
  have hchange : change g h u σ x i w =
      ratio g h x • fderiv ℝ (state g h u σ w) x (axis i) := by rw [he]; rfl
  by_cases hz : weight g h x = 0
  · have hm := scale_zero ((D.matrix_rate_bound x i).trans_eq hz)
    have hq : d g h • dq u σ x w i = 0 := by
      rcases le_or_gt ‖x‖ (3/2) with le|gt
      · rw [le_antisymm ((weight_inside g h le).trans_eq hz) (d_nonneg _ _),zero_smul]
      rw [D.flat_dq σ gt,smul_zero]
    rw [hz,zero_smul,he]
    exact (Prod.ext hm hq).symm
  rw [hchange,smul_smul,ratio,mul_div_cancel₀ _ hz]

theorem partial_eq (σ : Sign) (x : Space) (w : Sphere) (i : I) :
    Differentiate.partialX i (correction g h u σ) (x,w) =
      (weight g h x : ℂ) * (slope (state g h u σ w x,change g h u σ x i w) : ℂ) := by
  have he : (fun y => correction g h u σ (y,w)) =
      Complex.ofRealCLM ∘ (fun y => d g h * coeff (state g h u σ w y)) :=
    funext fun y => congrArg Complex.ofReal (D.speed_eq σ y w)
  have hc := (coeff_smooth (D.state_valid σ w x)).differentiableAt (by simp)
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x ((hc.hasFDerivAt.comp x
    (D.state_smooth σ w |>.differentiable (by simp) x).hasFDerivAt).const_mul (d g h))
  change fderiv ℝ (fun y => correction g h u σ (y,w)) x (axis i) = _
  rw [he]
  refine (DFunLike.congr_fun hd.fderiv (axis i)).trans ?_
  change ((d g h * fderiv ℝ coeff (state g h u σ w x)
    (fderiv ℝ (state g h u σ w) x (axis i)) : ℝ) : ℂ) = _
  rw [← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  change _ = weight g h x * fderiv ℝ coeff (state g h u σ w x) (change g h u σ x i w)
  rw [← smul_eq_mul,← map_smul,← D.change_eq,map_smul,smul_eq_mul]

end Input
end Curvature.Initial.PhysicalVelocity
