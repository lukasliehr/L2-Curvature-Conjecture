import Curvature.Optical.NormalizedPhase.Ray

/-!
# Pointwise lapse and angular bounds on a ray

Lemma `st:fd119-1:ray-bounds`. The square norms on I are extended real. The Gram form on the
diagonal satisfies `|J'| ≤ 2n(|χ|+|d|)J`, so `scalar_gram` applies for each angular vector, and
polarization gives the operator bound. The bounds for log b and its angular derivative
integrate the equations of `st:fd119-1:ray-equations`.
-/

open Filter Set Manifold MeasureTheory
open scoped Curvature.Optical.Slab ContDiff Manifold Topology Matrix.Norms.L2Operator
open scoped RealInnerProductSpace ENNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.NormalizedPhase

open Angular (Sphere Space ChartPlane planeAt)
open NormalData (Event Family Model)
open Dispersive (angularD angularD_comp)
open Chart (Form Lin)

variable {τ m : ℝ} {I : Set ℝ} {P : Product τ m I} {U : Family}

/-- The square norm over I of a field along the ray through x₀, with values in `[0,∞]`. -/
def rayNorm (I : Set ℝ) (F : Event → Space) (x₀ : Space) (H : Event → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun s => H (ray F x₀ s)) 2 (volume.restrict I)

section Pointwise

variable {p : Event} (hp : p ∈ P.slab) {θ : Sphere}
include hp

theorem Product.G_symm (v w : planeAt θ) : P.G U p θ v w = P.G U p θ w v := P.h_symm hp _ _

theorem Product.G_nonneg (v : planeAt θ) : 0 ≤ P.G U p θ v v := P.h_nonneg hp _

/-- The operator distance of G to the round metric from its diagonal. -/
theorem Product.gramDefect_of_diagonal {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ v : planeAt θ, |P.G U p θ v v - ‖v‖^2| ≤ c * ‖v‖^2) : P.gramDefect U p θ ≤ c := by
  refine gramDefect_le hc (polarize (B := fun v w => P.G U p θ v w - ⟪v,w⟫) (fun r s v w => ?_)
    fun v => ?_)
  · simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right]
    rw [P.G_symm hp w v,real_inner_comm v w]
    ring
  · rw [real_inner_self_eq_norm_sq]
    exact hd v

end Pointwise

section Bounds

variable (h : Phase P U) {θ : Sphere} {F G : Event → Space}
    (hF : PrefixFlow I (P.velocity U θ) F G) (x₀ : Space) {δ t : ℝ}
    (hδ : δ ∈ Icc (0:ℝ) (1/1000)) (ht : t ∈ I)
include h hF hδ ht

/-- The two first coefficients have a prefix integral at most 2δ. -/
theorem first_integral (hs : rayNorm I F x₀ (fun p => P.chiNorm U p θ) +
      rayNorm I F x₀ (fun p => |P.d U p θ|) ≤ ENNReal.ofReal δ) :
    ∫ s in (0:ℝ)..t, P.n (ray F x₀ s) *
      (P.chiNorm U (ray F x₀ s) θ + |P.d U (ray F x₀ s) θ|) ≤ 2 * δ :=
  prefix_integral P.time P.interval (ray_continuous hF x₀ P.smooth_n_on.continuousOn)
    (ray_continuous_norm hF x₀ h.continuous_norms.2.1)
    (ray_continuous_norm hF x₀ (H := fun p θ => |P.d U p θ|) h.continuous_norms.1)
    (fun s hs => ⟨(P.n_pos (ray_mem x₀ P F hs)).le,(P.lapse s hs _).2⟩)
    (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => abs_nonneg _) hδ.1 hs ht

theorem second_integral (hs : rayNorm I F x₀ (fun p => P.dualNorm p θ (P.zeta U)) +
      rayNorm I F x₀ (fun p => P.dualNorm p θ (P.kappaBar U)) ≤ ENNReal.ofReal δ) :
    ∫ s in (0:ℝ)..t, P.n (ray F x₀ s) * (P.dualNorm (ray F x₀ s) θ (P.zeta U) +
      P.dualNorm (ray F x₀ s) θ (P.kappaBar U)) ≤ 2 * δ :=
  prefix_integral P.time P.interval (ray_continuous hF x₀ P.smooth_n_on.continuousOn)
    (ray_continuous_norm hF x₀ (H := fun p θ => P.dualNorm p θ (P.zeta U)) h.continuous_norms.2.2.1)
    (ray_continuous_norm hF x₀ (H := fun p θ => P.dualNorm p θ (P.kappaBar U))
      h.continuous_norms.2.2.2)
    (fun s hs => ⟨(P.n_pos (ray_mem x₀ P F hs)).le,(P.lapse s hs _).2⟩)
    (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _) hδ.1 hs ht

/-- The Gram form on the diagonal. -/
theorem gram_diagonal (hs : rayNorm I F x₀ (fun p => P.chiNorm U p θ) +
      rayNorm I F x₀ (fun p => |P.d U p θ|) ≤ ENNReal.ofReal δ)
    (h1 : P.gramDefect U (0,x₀) θ ≤ δ) (v : planeAt θ) :
    |P.G U (ray F x₀ t) θ v v - ‖v‖^2| ≤ 6 * δ * ‖v‖^2 := by
  obtain ⟨ht0,hJ⟩ := prefix_subset P ht
  have hG : ContDiffOn ℝ ∞ (fun p => P.G U p θ v v) P.slab :=
    (P.smooth_h.clm_apply (h.smooth_W θ v)).clm_apply (h.smooth_W θ v)
  have hn := ray_continuous hF x₀ P.smooth_n_on.continuousOn
  have hc := ray_continuous_norm hF x₀ h.continuous_norms.2.1
  have hd := ray_continuous_norm hF x₀ (H := fun p θ => |P.d U p θ|) h.continuous_norms.1
  have hi := first_integral h hF x₀ hδ ht hs
  have hg := scalar_gram ht0 hδ (sq_nonneg ‖v‖)
    (J := fun s => P.G U (ray F x₀ s) θ v v)
    (D := fun s => P.n (ray F x₀ s) • P.along U (ray F x₀ s) θ (fun p => P.G U p θ v v))
    (a := fun s => 2 * (P.n (ray F x₀ s) * (P.chiNorm U (ray F x₀ s) θ + |P.d U (ray F x₀ s) θ|)))
    (fun s hs => P.G_nonneg (ray_mem x₀ P F (hJ hs)) v)
    ((ray_continuous hF x₀ hG.continuousOn).mono hJ)
    (fun _ s hs => (ray_deriv hF x₀ hG (hJ hs)).mono hJ)
    (fun _ => (along_continuous hF x₀ h hG).mono hJ)
    ((continuousOn_const.mul (hn.mul (hc.add hd))).mono hJ)
    (fun s hs => mul_nonneg zero_le_two (mul_nonneg (P.n_pos (ray_mem x₀ P F (hJ hs))).le
      (add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))))
    (by rw [intervalIntegral.integral_const_mul]; linarith)
    (by
      have he := Product.gramDefect_apply (P := P) (U := U) (p := (0,x₀)) v v
      rw [real_inner_self_eq_norm_sq] at he
      rw [ray_zero hF]
      refine he.trans ?_
      rw [mul_assoc,← sq]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
    (fun _ s hs => by
      have hp := ray_mem x₀ P F (hJ hs)
      have hn := P.n_pos hp
      have hG0 := P.G_nonneg (U := U) hp v
      have hx := Phase.chi_le hp θ (U := U) v
      rw [h.along_G hp,smul_eq_mul,abs_mul,abs_of_pos hn]
      have hb : |-2 * P.chi U (ray F x₀ s) θ (P.W U (ray F x₀ s) θ v) (P.W U (ray F x₀ s) θ v) -
          2 * P.d U (ray F x₀ s) θ * P.G U (ray F x₀ s) θ v v| ≤
          2 * (P.chiNorm U (ray F x₀ s) θ + |P.d U (ray F x₀ s) θ|) *
            P.G U (ray F x₀ s) θ v v := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_two,abs_of_nonneg hG0]
        linarith
      refine (mul_le_mul_of_nonneg_left hb hn.le).trans_eq ?_
      ring)
  rw [abs_le]
  constructor <;> linarith [hg.1,hg.2]

/-- The logarithm of the lapse on the ray. -/
theorem log_bound (hs : rayNorm I F x₀ (fun p => P.chiNorm U p θ) +
      rayNorm I F x₀ (fun p => |P.d U p θ|) ≤ ENNReal.ofReal δ)
    (h1 : |Real.log (P.b U (0,x₀) θ)| ≤ δ) :
    |Real.log (P.b U (ray F x₀ t) θ)| ≤ 3 * δ := by
  obtain ⟨ht0,hJ⟩ := prefix_subset P ht
  have hf : ContDiffOn ℝ ∞ (fun p => Real.log (P.b U p θ)) P.slab :=
    Phase.fixed (f := fun p θ => Real.log (P.b U p θ)) θ (h.smooth_logb θ)
  have hn := ray_continuous hF x₀ P.smooth_n_on.continuousOn
  have hc := ray_continuous_norm hF x₀ h.continuous_norms.2.1
  have hd := ray_continuous_norm hF x₀ (H := fun p θ => |P.d U p θ|) h.continuous_norms.1
  have hi := increment_le ht0 (fun s hs => (ray_deriv hF x₀ hf (hJ hs)).mono hJ)
    ((along_continuous hF x₀ h hf).mono hJ) ((hn.mul (hc.add hd)).mono hJ) (fun s hs => by
      have hp := ray_mem x₀ P F (hJ hs)
      have hn := P.n_pos hp
      rw [h.along_logb hp,smul_eq_mul,abs_mul,abs_of_pos hn,abs_neg]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) hn.le)
  have hi' := hi.trans (first_integral h hF x₀ hδ ht hs)
  rw [ray_zero hF] at hi'
  have ha := abs_sub_abs_le_abs_sub (Real.log (P.b U (ray F x₀ t) θ)) (Real.log (P.b U (0,x₀) θ))
  linarith

/-- The angular derivative of the logarithm of the lapse on the ray. -/
theorem q_bound (hs : rayNorm I F x₀ (fun p => P.chiNorm U p θ) +
      rayNorm I F x₀ (fun p => |P.d U p θ|) ≤ ENNReal.ofReal δ)
    (hs' : rayNorm I F x₀ (fun p => P.dualNorm p θ (P.zeta U)) +
      rayNorm I F x₀ (fun p => P.dualNorm p θ (P.kappaBar U)) ≤ ENNReal.ofReal δ)
    (h1 : P.gramDefect U (0,x₀) θ ≤ δ) (h2 : ‖P.q U (0,x₀) θ‖ ≤ δ) (v : planeAt θ) :
    |P.q U (ray F x₀ t) θ v| ≤ 5 * δ * ‖v‖ := by
  obtain ⟨ht0,hJ⟩ := prefix_subset P ht
  have hf := h.smooth_q θ v
  have hn := ray_continuous hF x₀ P.smooth_n_on.continuousOn
  have hc := ray_continuous_norm hF x₀ (H := fun p θ => P.dualNorm p θ (P.zeta U))
    h.continuous_norms.2.2.1
  have hd := ray_continuous_norm hF x₀ (H := fun p θ => P.dualNorm p θ (P.kappaBar U))
    h.continuous_norms.2.2.2
  have hi := increment_le ht0 (A := fun s => 2 * ‖v‖ * (P.n (ray F x₀ s) *
      (P.dualNorm (ray F x₀ s) θ (P.zeta U) + P.dualNorm (ray F x₀ s) θ (P.kappaBar U))))
    (fun s hs => (ray_deriv hF x₀ hf (hJ hs)).mono hJ)
    ((along_continuous hF x₀ h hf).mono hJ)
    ((continuousOn_const.mul (hn.mul (hc.add hd))).mono hJ) (fun s hs' => by
      have hp := ray_mem x₀ P F (hJ hs')
      have hn := P.n_pos hp
      have hg := gram_diagonal h hF x₀ hδ (hJ hs') hs h1 v
      have hW : P.G U (ray F x₀ s) θ v v ≤ (2*‖v‖)^2 := by
        have hv := sq_nonneg ‖v‖
        have h3 := (abs_le.mp hg).2
        have h4 : 6 * δ * ‖v‖^2 ≤ 1 * ‖v‖^2 :=
          mul_le_mul_of_nonneg_right (by linarith [hδ.2]) hv
        nlinarith
      have hr : √(P.G U (ray F x₀ s) θ v v) ≤ 2 * ‖v‖ :=
        Real.sqrt_le_iff.mpr ⟨by positivity,hW⟩
      have hz (α : Event → Sphere → Lin Space ℝ) :
          |α (ray F x₀ s) θ (P.W U (ray F x₀ s) θ v)| ≤
            P.dualNorm (ray F x₀ s) θ α * (2 * ‖v‖) :=
        (covector_le (P.h_invertible hp) (P.h_symm hp) (P.h_pos hp) _ _).trans
          (mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _))
      rw [h.along_q hp,smul_eq_mul,abs_mul,abs_of_pos hn,abs_neg]
      refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hz (P.zeta U))
        (hz (P.kappaBar U)))) hn.le).trans_eq ?_
      ring)
  have h3 := second_integral h hF x₀ hδ ht hs'
  rw [intervalIntegral.integral_const_mul,ray_zero hF] at hi
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * ‖v‖)
  have ha := abs_sub_abs_le_abs_sub (P.q U (ray F x₀ t) θ v) (P.q U (0,x₀) θ v)
  have h5 := ((P.q U (0,x₀) θ).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
  rw [Real.norm_eq_abs] at h5
  linarith

end Bounds

section Lapse

variable {b δ : ℝ} (hδ : δ ∈ Icc (0:ℝ) (1/1000)) (hb : 0 < b) (h : |Real.log b| ≤ 3 * δ)
include hδ hb h

/-- The bounds for b from its logarithm. -/
theorem lapse_bound : |b - 1| ≤ 4 * δ ∧ b ≤ 4/3 := by
  have h1 := abs_le.mp h
  have h2 : b ≤ Real.exp (3*δ) := (Real.log_le_iff_le_exp hb).mp h1.2
  have h3 : Real.exp (-(3*δ)) ≤ b := (Real.le_log_iff_exp_le hb).mp h1.1
  have h4 := Real.one_sub_le_exp_neg (3*δ)
  have h5 := Real.exp_bound_div_one_sub_of_interval (x := 3*δ) (by linarith [hδ.1])
    (by linarith [hδ.2])
  have h6 : (0:ℝ) < 1 - 3*δ := by linarith [hδ.2]
  have h7 : 1/(1-3*δ) ≤ 1 + 4*δ := by
    rw [div_le_iff₀ h6]
    nlinarith [hδ.1,hδ.2]
  refine ⟨abs_le.mpr ⟨?_,?_⟩,?_⟩ <;> linarith [hδ.1,hδ.2]

end Lapse

/-- Lemma `st:fd119-1:ray-bounds`. -/
theorem ray_bounds (h : Phase P U) {θ : Sphere} {F G : Event → Space}
    (hF : PrefixFlow I (P.velocity U θ) F G) (x₀ : Space) {δ : ℝ}
    (hδ : δ ∈ Icc (0:ℝ) (1/1000))
    (hs : rayNorm I F x₀ (fun p => P.chiNorm U p θ) + rayNorm I F x₀ (fun p => |P.d U p θ|) +
      rayNorm I F x₀ (fun p => P.dualNorm p θ (P.zeta U)) +
      rayNorm I F x₀ (fun p => P.dualNorm p θ (P.kappaBar U)) ≤ ENNReal.ofReal δ)
    (h0 : |Real.log (P.b U (0,x₀) θ)| + ‖P.q U (0,x₀) θ‖ ≤ δ)
    (h1 : P.gramDefect U (0,x₀) θ ≤ δ) :
    ∀ t ∈ I, P.gramDefect U (ray F x₀ t) θ ≤ 6 * δ ∧ |P.b U (ray F x₀ t) θ - 1| ≤ 4 * δ ∧
      ‖angularD (fun ν => P.b U (ray F x₀ t) ν) θ‖ ≤ 7 * δ := by
  intro t ht
  have hp : ray F x₀ t ∈ P.slab := ray_mem x₀ P F ht
  have hs1 : rayNorm I F x₀ (fun p => P.chiNorm U p θ) + rayNorm I F x₀ (fun p => |P.d U p θ|) ≤
      ENNReal.ofReal δ := (le_self_add.trans le_self_add).trans hs
  have hs2 : rayNorm I F x₀ (fun p => P.dualNorm p θ (P.zeta U)) +
      rayNorm I F x₀ (fun p => P.dualNorm p θ (P.kappaBar U)) ≤ ENNReal.ofReal δ := by
    refine le_trans ?_ hs
    rw [add_assoc]
    exact le_add_self
  have h2 : |Real.log (P.b U (0,x₀) θ)| ≤ δ := by linarith [norm_nonneg (P.q U (0,x₀) θ)]
  have h3 : ‖P.q U (0,x₀) θ‖ ≤ δ := by linarith [abs_nonneg (Real.log (P.b U (0,x₀) θ))]
  have hb := h.b_pos hp θ
  have hl := lapse_bound hδ hb (log_bound h hF x₀ hδ ht hs1 h2)
  refine ⟨P.gramDefect_of_diagonal hp (by linarith [hδ.1]) (gram_diagonal h hF x₀ hδ ht hs1 h1),
    hl.1,ContinuousLinearMap.opNorm_le_bound _ (by linarith [hδ.1]) fun v => ?_⟩
  have he : (fun ν => P.b U (ray F x₀ t) ν) =
      Real.exp ∘ fun ν => Real.log (P.b U (ray F x₀ t) ν) :=
    funext fun ν => (Real.exp_log (h.b_pos hp ν)).symm
  have hd := P.angle_differentiable (f := fun p ν => Real.log (P.b U p ν)) θ hp (h.smooth_logb θ)
  rw [he,angularD_comp Real.differentiableAt_exp hd]
  have hq := q_bound h hF x₀ hδ ht hs1 hs2 h1 h3 v
  have hx : fderiv ℝ Real.exp (Real.log (P.b U (ray F x₀ t) θ)) (P.q U (ray F x₀ t) θ v) =
      P.q U (ray F x₀ t) θ v * P.b U (ray F x₀ t) θ := by
    rw [(Real.hasDerivAt_exp _).hasFDerivAt.fderiv,Real.exp_log hb]
    simp
  change ‖fderiv ℝ Real.exp _ (P.q U (ray F x₀ t) θ v)‖ ≤ _
  rw [hx,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hb]
  have h4 := mul_le_mul hq hl.2 hb.le (by have := hδ.1; positivity)
  have h5 := mul_nonneg hδ.1 (norm_nonneg v)
  nlinarith

end Curvature.Optical.NormalizedPhase
