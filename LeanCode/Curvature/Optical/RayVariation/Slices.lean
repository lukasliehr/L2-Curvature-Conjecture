import Curvature.Analysis.GlobalInverse
import Curvature.Optical.RayVariation.Unique

/-!
# Global inverses of the ray projections

For `st:fd031-1:phase-construction`. A lower bound of the differential on a time prefix and its
uniform time modulus allow steps of a fixed length. In each step the next projection composed
with the previous inverse is a perturbation of the identity with derivative at most one half.
The inverse of each projection is unique, which defines one map for all times and angles.
-/

open Filter Set Manifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.NormalData.Rays

open Angular (Sphere Space)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 550000

variable {B : NormalBounds} {D : NormalData B} {σ : Sign} (R : D.Rays σ)

/-- The slice at time t and angle w has a smooth global inverse. -/
def Invertible (t : ℝ) (w : Sphere) : Prop :=
  ∃ G : Space → Space, ContDiff ℝ ∞ G ∧ (∀ y, G (R.F (t,y,w)) = y) ∧ ∀ x, R.F (t,G x,w) = x

/-- A lower bound for the differential of the projected rays on the prefix up to τ. -/
def Lower (τ l : ℝ) : Prop :=
  ∀ t ∈ Icc 0 τ, ∀ (y : Space) (w : Sphere) (v : Space), l * ‖v‖ ≤ ‖R.J t y w v‖

theorem has_J {t : ℝ} (ht : t ∈ Icc 0 B.L) (y : Space) (w : Sphere) :
    HasFDerivAt (fun x => R.F (t,x,w)) (R.J t y w) y :=
  ((R.F_smooth ht w).differentiable (by simp) y).hasFDerivAt

theorem invertible_zero (w : Sphere) : R.Invertible 0 w :=
  ⟨id,contDiff_id,fun y => R.initialF y w,fun x => R.initialF x w⟩

variable {R} {τ l : ℝ}

/-- One step of the continuation of the inverse. -/
theorem Invertible.step (hL : τ ≤ B.L) (h : R.Lower τ l) {s t : ℝ}
    (hs : s ∈ Icc 0 τ) (ht : t ∈ Icc 0 τ) (hd : B.D * |t-s| ≤ l/2) {w : Sphere}
    (hi : R.Invertible s w) : R.Invertible t w := by
  obtain ⟨G,hG,h₁,h₂⟩ := hi
  have hs' : s ∈ Icc 0 B.L := ⟨hs.1,hs.2.trans hL⟩
  have ht' : t ∈ Icc 0 B.L := ⟨ht.1,ht.2.trans hL⟩
  let b : Space → Space := fun x => R.F (t,G x,w) - x
  have hb : ContDiff ℝ ∞ b := ((R.F_smooth ht' w).comp hG).sub contDiff_id
  have hn (x : Space) : ‖fderiv ℝ b x‖ ≤ 1/2 := by
    have hg := (hG.differentiable (by simp) x).hasFDerivAt
    have hj := (R.has_J hs' (G x) w).comp x hg
    have hid := hj.unique ((hasFDerivAt_id x).congr_of_eventuallyEq (.of_forall h₂))
    have he : fderiv ℝ b x = (R.J t (G x) w - R.J s (G x) w).comp (fderiv ℝ G x) := by
      have hf : HasFDerivAt b ((R.J t (G x) w).comp (fderiv ℝ G x) - .id ℝ Space) x :=
        ((R.has_J ht' (G x) w).comp x hg).sub (hasFDerivAt_id x)
      rw [hf.fderiv,ContinuousLinearMap.sub_comp,hid]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    have hv : l * ‖fderiv ℝ G x v‖ ≤ ‖v‖ :=
      (h s hs (G x) w (fderiv ℝ G x v)).trans_eq
        (congrArg (fun z : Space => ‖z‖) (DFunLike.congr_fun hid v))
    rw [he]
    refine ((R.J t (G x) w - R.J s (G x) w).le_opNorm (fderiv ℝ G x v)).trans ?_
    refine (mul_le_mul_of_nonneg_right ((R.J_lipschitz ht' (G x) w hs').trans hd)
      (norm_nonneg (fderiv ℝ G x v))).trans ?_
    calc l/2 * ‖fderiv ℝ G x v‖ = 1/2 * (l * ‖fderiv ℝ G x v‖) := by ring
      _ ≤ 1/2 * ‖v‖ := mul_le_mul_of_nonneg_left hv (by norm_num)
  obtain ⟨Q,hQ₁,hQ₂,hQ,-⟩ := global_inverse hb (by norm_num) (by norm_num) hn
  have hQ₁' (x : Space) : Q (R.F (t,G x,w)) = x := by
    have he := hQ₁ x
    simpa [b] using he
  have hQ₂' (x : Space) : R.F (t,G (Q x),w) = x := by
    have he := hQ₂ x
    simpa [b] using he
  refine ⟨G ∘ Q,hG.comp hQ,fun y => ?_,hQ₂'⟩
  have he := hQ₁' (R.F (s,y,w))
  rw [h₁] at he
  exact (congrArg G he).trans (h₁ y)

/-- Every projection on the prefix is a diffeomorphism of the whole space. -/
theorem Lower.invertible (h : R.Lower τ l) (hL : τ ≤ B.L) (hl : 0 < l) {t : ℝ}
    (ht : t ∈ Icc 0 τ) (w : Sphere) : R.Invertible t w := by
  have hD := B.D_pos
  have hn (n : ℕ) : ∀ t ∈ Icc 0 τ, B.D * t ≤ n * (l/2) → R.Invertible t w := by
    induction n with
    | zero =>
      intro t ht h₀
      rw [Nat.cast_zero,zero_mul] at h₀
      have he : t = 0 := le_antisymm (nonpos_of_mul_nonpos_right h₀ hD) ht.1
      exact he ▸ R.invertible_zero w
    | succ n ih =>
      intro t ht h₀
      push_cast at h₀
      let r := l/2/B.D
      have hr : B.D * r = l/2 := mul_div_cancel₀ _ hD.ne'
      have hr₀ : 0 < r := div_pos (half_pos hl) hD
      by_cases hc : t ≤ r
      · refine (R.invertible_zero w).step hL h ⟨le_rfl,ht.1.trans ht.2⟩ ht ?_
        rw [sub_zero,abs_of_nonneg ht.1,← hr]
        exact mul_le_mul_of_nonneg_left hc hD.le
      · have hs : t-r ∈ Icc 0 τ :=
          ⟨sub_nonneg.mpr (not_le.mp hc).le,(sub_le_self t hr₀.le).trans ht.2⟩
        refine (ih (t-r) hs (by rw [mul_sub,hr]; linarith)).step hL h hs ht ?_
        rw [sub_sub_cancel,abs_of_pos hr₀,hr]
  obtain ⟨n,hh⟩ := exists_nat_ge (B.D * t / (l/2))
  exact hn n t ht ((div_le_iff₀ (half_pos hl)).mp hh)

end Curvature.Optical.NormalData.Rays
