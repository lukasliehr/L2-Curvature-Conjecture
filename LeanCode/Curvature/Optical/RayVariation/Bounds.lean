import Curvature.Optical.NormalRays.Growth
import Curvature.Optical.RayVariation.Mixed
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Variation of the projected ray and its momentum

Lemma `st:fd031-1:ray-variation`. The constants are functions of the numerical bounds alone.
The sum of the two operator norms is the norm of the pair in an `ℓ¹` product, where the
continuous Gronwall estimate applies directly.
-/

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical

namespace NormalBounds

variable (B : NormalBounds)

/-- The growth rate `B = 1 + b_px + b_pp/r₋ + b_xx r₊` of the variation. -/
def rate := 1 + B.bpx + B.bpp / B.rMinus + B.bxx * B.rPlus

/-- The bound `S = (1+K₀)e^{BL}` of the variation. -/
def S := (1 + B.K₀) * Real.exp (B.rate * B.L)

/-- The bound `D = BS` for the time derivative of the variation. -/
def D := B.rate * B.S

theorem one_le_rate : 1 ≤ B.rate := by
  have h₁ := B.bpx_nonneg
  have h₂ := div_nonneg B.bpp_pos.le B.rMinus_pos.le
  have h₃ := mul_nonneg B.bxx_nonneg B.rPlus_pos.le
  unfold rate
  linarith

theorem rate_pos : 0 < B.rate := zero_lt_one.trans_le B.one_le_rate

theorem one_le_S : 1 ≤ B.S :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right B.hessian_nonneg)
    (Real.one_le_exp (mul_nonneg B.rate_pos.le B.time_pos.le))

theorem S_pos : 0 < B.S := zero_lt_one.trans_le B.one_le_S

theorem D_pos : 0 < B.D := mul_pos B.rate_pos B.S_pos

end NormalBounds

/-- The Gronwall estimate for the sum of two norms. -/
theorem pair_gronwall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {L c r : ℝ}
    {f g f' g' : ℝ → V} (hf : ∀ s ∈ Icc 0 L, HasDerivWithinAt f (f' s) (Icc 0 L) s)
    (hg : ∀ s ∈ Icc 0 L, HasDerivWithinAt g (g' s) (Icc 0 L) s) (h₀ : ‖f 0‖ + ‖g 0‖ ≤ c)
    (hb : ∀ s ∈ Icc 0 L, ‖f' s‖ + ‖g' s‖ ≤ r * (‖f s‖ + ‖g s‖)) {t : ℝ} (ht : t ∈ Icc 0 L) :
    ‖f t‖ + ‖g t‖ ≤ c * Real.exp (r*t) := by
  let T := (WithLp.prodContinuousLinearEquiv 1 ℝ V V).symm
  have hT (a : V × V) : ‖T a‖ = ‖a.1‖ + ‖a.2‖ := WithLp.prod_norm_eq_of_L1 _
  have hd (s : ℝ) (hs : s ∈ Icc 0 L) :
      HasDerivWithinAt (fun s => T (f s,g s)) (T (f' s,g' s)) (Icc 0 L) s :=
    T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s ((hf s hs).prodMk (hg s hs))
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s => T (f s,g s))
    (f' := fun s => T (f' s,g' s)) (δ := c) (K := r) (ε := 0)
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)) ((hT _).trans_le h₀)
    (fun s hs => by
      rw [add_zero,hT,hT]
      exact hb s (Ico_subset_Icc_self hs)) t ht
  rwa [gronwallBound_ε0,sub_zero,hT] at h

namespace NormalData.Rays

open Angular (Sphere Space)
open Parabolic (spatialDeriv)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 550000

variable {B : NormalBounds} {D : NormalData B} {σ : Sign} (R : D.Rays σ) {t : ℝ}
    (ht : t ∈ Icc 0 B.L) (y : Space) (w : Sphere)

/-- The derivative of J given by the variational equations. -/
def Jdot (t : ℝ) (y : Space) (w : Sphere) : Space →L[ℝ] Space :=
  -(D.Hpx σ t (R.F (t,y,w)) (R.P (t,y,w))).comp (R.J t y w) -
    (D.Hpp σ t (R.F (t,y,w)) (R.P (t,y,w))).comp (R.K t y w)

/-- The derivative of K given by the variational equations. -/
def Kdot (t : ℝ) (y : Space) (w : Sphere) : Space →L[ℝ] Space :=
  (D.Hxx σ t (R.F (t,y,w)) (R.P (t,y,w))).comp (R.J t y w) +
    (D.Hxp σ t (R.F (t,y,w)) (R.P (t,y,w))).comp (R.K t y w)

include ht

/-- The variational equations, one-sided at both caps. -/
theorem variation :
    HasDerivWithinAt (fun s => R.J s y w) (R.Jdot t y w) (Icc 0 B.L) t ∧
    HasDerivWithinAt (fun s => R.K s y w) (R.Kdot t y w) (Icc 0 B.L) t :=
  D.label_variation σ (X := fun z : Event => R.F (z.1,z.2,w))
    (Q := fun z : Event => R.P (z.1,z.2,w)) ht
    (fixed_angle R.smoothF w _ ⟨ht,mem_univ _⟩) (fixed_angle R.smoothP w _ ⟨ht,mem_univ _⟩)
    (R.nonzero t ht y w) (.of_forall fun x => R.position t ht x w)
    (.of_forall fun x => R.momentum t ht x w)

theorem block_bounds :
    ‖D.Hpp σ t (R.F (t,y,w)) (R.P (t,y,w))‖ ≤ B.bpp / B.rMinus ∧
    ‖D.Hxx σ t (R.F (t,y,w)) (R.P (t,y,w))‖ ≤ B.bxx * B.rPlus := by
  have hn := R.nonzero t ht y w
  have hb := R.bounds ht y w
  exact ⟨(D.Hpp_bound σ ht _ hn).trans
      (div_le_div_of_nonneg_left B.bpp_pos.le B.rMinus_pos hb.1),
    (D.Hxx_bound σ ht _ hn).trans (mul_le_mul_of_nonneg_left hb.2 B.bxx_nonneg)⟩

theorem dot_bound :
    ‖R.Jdot t y w‖ + ‖R.Kdot t y w‖ ≤ B.rate * (‖R.J t y w‖ + ‖R.K t y w‖) := by
  have hn := R.nonzero t ht y w
  obtain ⟨h₁,h₂⟩ := R.block_bounds ht y w
  have h₃ := D.Hpx_bound σ ht (R.F (t,y,w)) hn
  have h₄ := D.Hxp_bound σ ht (R.F (t,y,w)) hn
  have hJ : ‖R.Jdot t y w‖ ≤ B.bpx * ‖R.J t y w‖ + B.bpp / B.rMinus * ‖R.K t y w‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _))
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  have hK : ‖R.Kdot t y w‖ ≤ B.bxx * B.rPlus * ‖R.J t y w‖ + B.bpx * ‖R.K t y w‖ :=
    (norm_add_le _ _).trans (add_le_add
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)))
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right h₄ (norm_nonneg _))))
  have hj := norm_nonneg (R.J t y w)
  have hk := norm_nonneg (R.K t y w)
  have e₁ := mul_nonneg (div_nonneg B.bpp_pos.le B.rMinus_pos.le) hj
  have e₂ := mul_nonneg (mul_nonneg B.bxx_nonneg B.rPlus_pos.le) hk
  unfold NormalBounds.rate
  nlinarith

/-- Lemma `st:fd031-1:ray-variation`, the bound for both label derivatives. -/
theorem variation_bound : ‖R.J t y w‖ + ‖R.K t y w‖ ≤ B.S := by
  have h₀ : ‖R.J 0 y w‖ + ‖R.K 0 y w‖ ≤ 1 + B.K₀ := by
    refine add_le_add ?_ (R.K_zero_bound y w)
    rw [R.J_zero]
    exact ContinuousLinearMap.norm_id_le
  refine (pair_gronwall (fun s hs => (R.variation hs y w).1) (fun s hs => (R.variation hs y w).2)
    h₀ (fun s hs => R.dot_bound hs y w) ht).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 B.rate_pos.le))
    (add_nonneg zero_le_one B.hessian_nonneg)

theorem J_bound : ‖R.J t y w‖ ≤ B.S :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (R.variation_bound ht y w)

theorem Jdot_bound : ‖R.Jdot t y w‖ ≤ B.D :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans ((R.dot_bound ht y w).trans
    (mul_le_mul_of_nonneg_left (R.variation_bound ht y w) B.rate_pos.le))

/-- Lemma `st:fd031-1:ray-variation`, the uniform time modulus of J. -/
theorem J_lipschitz {s : ℝ} (hs : s ∈ Icc 0 B.L) :
    ‖R.J t y w - R.J s y w‖ ≤ B.D * |t-s| :=
  (convex_Icc 0 B.L).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ hr => (R.variation hr y w).1) (fun _ hr => R.Jdot_bound hr y w) hs ht

end NormalData.Rays
end Curvature.Optical
