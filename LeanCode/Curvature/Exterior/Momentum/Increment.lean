import Curvature.Exterior.RayBounds

/-!
# A two-point estimate for differentiated rays

For `st:fd094-2:higher-momentum` the position is controlled at the final
time and the momentum at the initial time. Maximize their weighted sum
on the same closed interval before estimating either increment.
-/

open Set
noncomputable section

namespace Curvature.Exterior.Momentum

open Angular (Space)

def T (L A B : ℝ) := 8/5 * (1 + 4*L*A + 2*B)

variable {L A B ε s : ℝ} {x p : ℝ → Space}

theorem one_le_T (hL : 1 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B) : 1 ≤ T L A B := by
  unfold T
  linarith only [mul_nonneg (zero_le_one.trans hL) hA,hB]

theorem small_force (hL : 1 ≤ L) (hε : 0 ≤ ε) (hsmall : L*(1+4*L)*ε ≤ 1/8) :
    L*ε ≤ 1/8 :=
  (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hL)
    (by linarith : 1 ≤ 1+4*L)) hε).trans hsmall

private theorem absorb {M : ℝ} (hL : 1 ≤ L) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hsmall : L*(1+4*L)*ε ≤ 1/8) (hM : 0 ≤ M)
    (hm : M ≤ ((L*ε+1/4)*M+B+1) + 4*L*(ε*(L*M+B)+A)) :
    M ≤ T L A B := by
  have h₁ : 4*L*ε ≤ 1 := by linarith only [small_force hL hε hsmall]
  unfold T
  linarith only [hm, mul_le_mul_of_nonneg_right h₁ hB, mul_le_mul_of_nonneg_right hsmall hM]

/-- The first conclusion uses the square-sum norm on the position and
momentum pair. The terminal increment retains the factor `ε*s`. -/
theorem increment (hL : 1 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hsmall : L*(1+4*L)*ε ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hx : ContinuousOn x (Icc 0 s)) (hp : ContinuousOn p (Icc 0 s))
    (hend : ‖x s‖ ≤ 1) (hinit : ‖p 0‖ ≤ A)
    (hd : ∀ t ∈ Ioo 0 s, ∃ u v, HasDerivAt x u t ∧ HasDerivAt p v t ∧
      ‖u‖ ≤ L*ε*‖x t‖ + L*‖p t‖ + B ∧ ‖v‖ ≤ ε*(L*(‖x t‖ + ‖p t‖) + B)) :
    (∀ t ∈ Icc 0 s, ‖(WithLp.toLp 2 (x t,p t) : ScaledPhase.Pair)‖ ≤ T L A B) ∧
      ‖p s - p 0‖ ≤ ε*s*(L*T L A B+B) := by
  let F := fun t => ‖x t‖ + 4*L*‖p t‖
  have hc : ContinuousOn F (Icc 0 s) := hx.norm.add (continuousOn_const.mul hp.norm)
  obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs.1) hc
  let M := F r
  have hM : 0 ≤ M := by unfold M F; positivity
  have hpair (t) (ht : t ∈ Icc 0 s) : ‖x t‖ + ‖p t‖ ≤ M ∧ L*‖p t‖ ≤ M/4 := by
    have h : ‖x t‖ + 4*L*‖p t‖ ≤ M := hmax ht
    have h₁ := le_mul_of_one_le_left (norm_nonneg (p t)) (by linarith : 1 ≤ 4*L)
    exact ⟨by linarith only [h,h₁], by linarith only [h,norm_nonneg (x t)]⟩
  have hx' : ‖x s - x r‖ ≤ ((L*ε+1/4)*M+B)*(s-r) := by
    refine PhysicalRays.increment hr.2 (by positivity) (hx.mono (Icc_subset_Icc_left hr.1)) ?_
    intro t ht
    have ht' := Ioo_subset_Ioo_left hr.1 ht
    obtain ⟨u,_,hu,_,hb,_⟩ := hd t ht'
    obtain ⟨h,h'⟩ := hpair t (Ioo_subset_Icc_self ht')
    have h₁ := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (norm_nonneg _)).trans h)
      (by positivity : 0 ≤ L*ε)
    exact ⟨u,hu,by linarith only [hb,h',h₁]⟩
  have hp' (t) (ht : t ∈ Icc 0 s) : ‖p t - p 0‖ ≤ ε*(L*M+B)*t := by
    refine (PhysicalRays.increment (C := ε*(L*M+B)) ht.1 (by positivity)
      (hp.mono (Icc_subset_Icc_right ht.2)) ?_).trans_eq (by rw [sub_zero])
    intro u hu
    have hu' := Ioo_subset_Ioo_right ht.2 hu
    obtain ⟨_,v,_,hv,_,hb⟩ := hd u hu'
    exact ⟨v,hv,hb.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hpair u (Ioo_subset_Icc_self hu')).1
        (zero_le_one.trans hL)) le_rfl) hε)⟩
  have hMT : M ≤ T L A B := by
    rw [norm_sub_rev] at hx'
    have h₁ := hx'.trans (mul_le_of_le_one_right (by positivity)
      ((sub_le_self s hr.1).trans hs.2))
    have h₂ := (hp' r hr).trans (mul_le_of_le_one_right (by positivity) (hr.2.trans hs.2))
    apply absorb hL hB hε hsmall hM
    exact add_le_add ((norm_le_norm_sub_add (x r) (x s)).trans (add_le_add h₁ hend))
      (mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add (p r) (p 0)).trans
        (add_le_add h₂ hinit)) (by positivity))
  constructor
  · intro t ht
    apply le_of_sq_le_sq _ (zero_le_one.trans (one_le_T hL hA hB))
    rw [WithLp.prod_norm_sq_eq_of_L2]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ((hpair t ht).1.trans hMT) 2)
    change ‖x t‖ ^ 2 + ‖p t‖ ^ 2 ≤ (‖x t‖ + ‖p t‖) ^ 2
    nlinarith only [mul_nonneg (norm_nonneg (x t)) (norm_nonneg (p t))]
  · refine (hp' s (right_mem_Icc.mpr hs.1)).trans ?_
    rw [mul_right_comm ε]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hMT (zero_le_one.trans hL)) le_rfl) (mul_nonneg hε hs.1)

end Curvature.Exterior.Momentum
