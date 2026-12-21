import Curvature.Parabolic.Background.Calculus
import Curvature.Measure.Mollifier.Weak
import Curvature.Analysis.MixedProduct.Open

/-!
# Uniform jets after rescaling a transition annulus

In units of one annular width, the argument of the transition is
a quadratic polynomial whose coefficients lie in a fixed compact
set. Take the derivative bounds on that set before choosing either
radius or the center.
-/

open Filter Metric Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Cutoffs
open Sobolev (Domain directional axis directional_contDiff)

abbrev Plane := Domain 2
private abbrev Params := ℝ × Plane × ℝ

private def profile (z : Params × Plane) : ℝ :=
  Real.smoothTransition (z.1.1 - 2*⟪z.1.2.1,z.2⟫ - z.1.2.2 * ‖z.2‖^2)

private theorem profile_smooth : ContDiff ℝ ∞ profile := by
  apply Real.smoothTransition.contDiff.comp
  exact ((contDiff_fst.fst).sub (contDiff_const.mul
    ((contDiff_fst.snd.fst).inner ℝ contDiff_snd))).sub
    ((contDiff_fst.snd.snd).mul (contDiff_snd.norm_sq ℝ))

private theorem profile_derivative (w : List Plane) (p : Params) :
    directional w (fun x => profile (p,x)) =
      fun x => directional (w.map fun v => (0,v)) profile (p,x) := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    rw [directional,ih]
    funext x
    let l := w.map (fun u => ((0:Params),u))
    have hg := ((directional_contDiff profile_smooth l).differentiable (by simp) (p,x)).hasFDerivAt
    have hh := hg.comp x ((hasFDerivAt_const (𝕜 := ℝ) p x).prodMk (hasFDerivAt_id x))
    change fderiv ℝ (directional l profile ∘ (fun y => (p,y))) x v =
      fderiv ℝ (directional l profile) (p,x) (0,v)
    rw [hh.fderiv]
    rfl

private theorem profile_bound (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p : Params, ‖p‖ ≤ 1 → ∀ w : Fin m → Fin 2,
      ‖directional ((List.ofFn w).map axis) (fun x => profile (p,x)) 0‖ ≤ B := by
  have hn := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have hc := profile_smooth.continuous_iteratedFDeriv hn
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Params × Plane) 1).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 1 B,le_max_left _ _,fun p hp w => ?_⟩
  let v : Fin m → Params × Plane := fun i => (0,axis (w i))
  have hv : ∀ i, ‖v i‖ = 1 := by
    intro i
    simp [v,Prod.norm_def,Sobolev.norm_axis]
  have h : (p,(0:Plane)) ∈ closedBall (0 : Params × Plane) 1 := by
    rw [mem_closedBall_zero_iff,Prod.norm_def,norm_zero]
    exact max_le hp zero_le_one
  rw [profile_derivative,List.map_ofFn,List.map_ofFn]
  have he := Sobolev.directional_eq_iteratedFDeriv isOpen_univ
    (profile_smooth.of_le hn).contDiffOn le_rfl v (mem_univ (p,0))
  refine (congrArg norm he).trans_le ((ContinuousMultilinearMap.le_opNorm _ v).trans ?_)
  · simp only [hv,Finset.prod_const_one,mul_one]
    exact (hB _ h).trans (le_max_right _ _)

def spatial (c : Plane) (a b : ℝ) (x : Plane) :=
  Real.smoothTransition ((b^2 - ‖x-c‖^2)/(b^2-a^2))

theorem spatial_smooth (c : Plane) (a b : ℝ) : ContDiff ℝ ∞ (spatial c a b) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _)

theorem spatial_range (c : Plane) (a b : ℝ) (x : Plane) : spatial c a b x ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

variable {a b : ℝ} {x c : Plane}

theorem spatial_one (ha : 0 < a) (hab : a < b) (hx : ‖x-c‖ ≤ a) : spatial c a b x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by nlinarith : 0 < b^2-a^2),one_mul]
  exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) _

theorem spatial_zero (ha : 0 < a) (hab : a < b) (hx : b ≤ ‖x-c‖) : spatial c a b x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (pow_le_pow_left₀ (ha.trans hab).le hx 2)) (by nlinarith)

theorem spatial_support (c : Plane) (ha : 0 < a) (hab : a < b) :
    tsupport (spatial c a b) ⊆ closedBall c b :=
  closure_minimal (fun _ hx => mem_closedBall_iff_norm.mpr
    (le_of_not_gt fun h => hx (spatial_zero ha hab h.le))) isClosed_closedBall

theorem spatial_compact (c : Plane) (ha : 0 < a) (hab : a < b) :
    HasCompactSupport (spatial c a b) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (spatial_support c ha hab)

private def params (x c : Plane) (a b : ℝ) : Params :=
  ((b^2-‖x-c‖^2)/(b^2-a^2),(a+b)⁻¹ • (x-c),(b-a)/(a+b))

private theorem normalize (ha : 0 < a) (hab : a < b) (x c : Plane) :
    (fun y => spatial c a b (x+(b-a) • y)) = fun y => profile (params x c a b,y) := by
  funext y
  have hp := sub_pos.mpr hab
  have hq : 0 < a+b := by linarith
  unfold spatial profile params
  dsimp only
  congr 1
  rw [add_sub_right_comm,norm_add_sq_real,real_inner_smul_right,
    real_inner_smul_left,norm_smul,Real.norm_of_nonneg hp.le,
    show b^2-a^2 = (b-a)*(a+b) by ring]
  field_simp
  ring

private theorem params_bound (ha : 0 < a) (hab : a < b) (hx : a ≤ ‖x-c‖)
    (hy : ‖x-c‖ ≤ b) : ‖params x c a b‖ ≤ 1 := by
  have hp : 0 < b^2-a^2 := by nlinarith
  have hq : 0 < a+b := by linarith
  have h₀ : a^2 ≤ ‖x-c‖^2 := pow_le_pow_left₀ ha.le hx _
  have h₁ : ‖x-c‖^2 ≤ b^2 := pow_le_pow_left₀ (norm_nonneg _) hy _
  simp only [params,Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (div_nonneg (sub_nonneg.mpr h₁) hp.le),abs_of_pos (inv_pos.mpr hq),
    abs_of_pos (div_pos (sub_pos.mpr hab) hq)]
  rw [max_le_iff,max_le_iff,div_le_iff₀ hp,inv_mul_le_iff₀ hq,div_le_iff₀ hq]
  exact ⟨by linarith,by linarith,by linarith⟩

private theorem constant_bound {u : Plane → ℝ} {r : ℝ} (h : u =ᶠ[𝓝 x] fun _ => r)
    (w : List Plane) (hw : w ≠ []) : directional w u x = 0 := by
  rw [(Sobolev.directional_congr h w).eq_of_nhds]
  cases w with
  | nil => contradiction
  | cons v l =>
    have hu : ∃ t : ℝ, directional l (fun _ : Plane => r) = fun _ => t := by
      induction l with
      | nil => exact ⟨r,rfl⟩
      | cons w l ih =>
        obtain ⟨t,ht⟩ := ih (by simp)
        exact ⟨0,by simp [directional,ht]⟩
    obtain ⟨t,ht⟩ := hu
    simp [directional,ht]

theorem numerical_bounds (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ c : Plane, ∀ a b : ℝ, 0 < a → a < b →
      ∀ w : Fin m → Fin 2, ∀ x, ‖directional ((List.ofFn w).map axis) (spatial c a b) x‖ ≤
        B * ((b-a)⁻¹)^m := by
  obtain ⟨B,hB,h⟩ := profile_bound m
  refine ⟨B,hB,fun c a b ha hab w x => ?_⟩
  let l := (List.ofFn w).map axis
  have hl : l.length = m := by simp [l]
  have hd := sub_pos.mpr hab
  have hb := zero_lt_one.trans_le hB
  change ‖directional l (spatial c a b) x‖ ≤ _
  by_cases hn : l = []
  · rw [← hl,hn,directional,Real.norm_of_nonneg (spatial_range ..).1,List.length_nil,pow_zero,mul_one]
    exact (spatial_range ..).2.trans hB
  by_cases hi : ‖x-c‖ < a
  · have hh : spatial c a b =ᶠ[𝓝 x] fun _ => 1 :=
      ((continuous_id.sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds hi)).mono
        fun _ hy => spatial_one ha hab hy.le
    rw [constant_bound hh l hn,norm_zero]
    positivity
  by_cases ho : b < ‖x-c‖
  · have hh : spatial c a b =ᶠ[𝓝 x] fun _ => 0 :=
      ((continuous_id.sub continuous_const).norm.continuousAt.eventually (lt_mem_nhds ho)).mono
        fun _ hy => spatial_zero ha hab hy.le
    rw [constant_bound hh l hn,norm_zero]
    positivity
  have he := congrFun (Sobolev.directional_affine (spatial_smooth c a b) l x (b-a)) 0
  rw [normalize ha hab,smul_zero,add_zero,hl] at he
  rw [inv_pow,le_mul_inv_iff₀ (pow_pos hd m),mul_comm]
  have hu := h _ (params_bound ha hab (le_of_not_gt hi) (le_of_not_gt ho)) w
  change ‖directional l (fun y => profile (params x c a b,y)) 0‖ ≤ B at hu
  rw [he,norm_mul,Real.norm_of_nonneg (pow_pos hd m).le] at hu
  exact hu

end Curvature.Parabolic.Cutoffs
