import Curvature.Hilbert.Implicit
import Curvature.Calculus.Products
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Smooth inversion of a decaying perturbation

The analytic step of `st:classical-extension:map` for the bilinear
multiplication on the perturbation space. No unit in that space and no
associativity are required for the fixed point argument.
-/

open Filter Metric Set Finset
open scoped ContDiff

noncomputable section

namespace Curvature

theorem Calculus.BoundedJets.clm_apply {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {O S : Set E}
    {f : E → F →L[ℝ] G} {g : E → F}
    (ho : IsOpen O) (hs : S ⊆ O) (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O)
    (bf : Calculus.BoundedJets f S) (bg : Calculus.BoundedJets g S) :
    Calculus.BoundedJets (fun t => f t (g t)) S := by
  obtain ⟨A, hA⟩ := bf
  obtain ⟨B, hB⟩ := bg
  refine ⟨fun n => ∑ i ∈ range (n+1), (n.choose i : ℝ) * A i * B (n-i), fun n x hx => ?_⟩
  have he := norm_iteratedFDerivWithin_clm_apply hf hg ho.uniqueDiffOn (hs hx)
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
  simp only [iteratedFDerivWithin_of_isOpen _ ho (hs hx)] at he
  refine he.trans (sum_le_sum fun i _ => mul_le_mul
    (mul_le_mul_of_nonneg_left (hA i x hx) (by positivity)) (hB _ x hx)
    (norm_nonneg _) (mul_nonneg (by positivity) ?_))
  exact (norm_nonneg _).trans (hA _ x hx)

namespace Hilbert

open ImplicitBall Calculus

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

def equation (R : A →L[ℝ] A →L[ℝ] A) (p : Domain A A) : A := p.snd + p.fst + R p.fst p.snd

theorem equation_smooth (R : A →L[ℝ] A →L[ℝ] A) : ContDiff ℝ ∞ (equation R) :=
  ((WithLp.sndL 1 ℝ A A).contDiff.add (WithLp.fstL 1 ℝ A A).contDiff).add
    ((R.comp (WithLp.fstL 1 ℝ A A)).contDiff.clm_apply (WithLp.sndL 1 ℝ A A).contDiff)

theorem equation_bound (R : A →L[ℝ] A →L[ℝ] A) {S : Set (Domain A A)}
    (hs : Bornology.IsBounded S) : BoundedJets (equation R) S := by
  let L := WithLp.fstL 1 ℝ A A
  let M := WithLp.sndL 1 ℝ A A
  exact BoundedJets.add isOpen_univ (subset_univ _)
    (M + L).contDiff.contDiffOn ((R.comp L).contDiff.clm_apply M.contDiff).contDiffOn
    (BoundedJets.linear hs (M + L)) (BoundedJets.clm_apply isOpen_univ (subset_univ _)
      (R.comp L).contDiff.contDiffOn M.contDiff.contDiffOn
      (BoundedJets.linear hs (R.comp L)) (BoundedJets.linear hs M))

theorem equation_dy (R : A →L[ℝ] A →L[ℝ] A) (x y : A) :
    Dy (equation R) x y = ContinuousLinearMap.id ℝ A + R x := by
  have hd := (((equation_smooth R).differentiable (by simp)) (pair x y)).hasFDerivAt.comp y
    (vertical_derivative x y)
  exact hd.unique (((hasFDerivAt_id (𝕜 := ℝ) y).add_const x).fun_add (R x).hasFDerivAt)

theorem equation_small {R : A →L[ℝ] A →L[ℝ] A} {x y : A}
    (hR : ‖R‖ * ‖x‖ ≤ 1 / 2) (he : equation R (pair x y) = 0) : ‖y‖ ≤ 2 * ‖x‖ := by
  change y + x + R x y = 0 at he
  have hb := (R.le_opNorm₂ x y).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
  have hi : y = -(x + R x y) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc, he])
  have ht := norm_add_le x (R x y)
  have hy : ‖y‖ = ‖x + R x y‖ := (congrArg norm hi).trans (norm_neg _)
  linarith

theorem bilinear_inverse [CompleteSpace A] (R : A →L[ℝ] A →L[ℝ] A) {τ : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2) (hR : ‖R‖ * τ ≤ 1 / 2) :
    ∃ B : A → A, ContDiffOn ℝ ∞ B (ball 0 τ) ∧
      (∀ h ∈ ball (0 : A) τ, B h + h + R h (B h) = 0 ∧ ‖B h‖ ≤ 2 * ‖h‖) ∧
      (∀ m : ℕ, ∃ C : ℝ, ∀ h ∈ ball (0 : A) τ, ‖iteratedFDeriv ℝ m B h‖ ≤ C) := by
  obtain ⟨M, hM⟩ := equation_bound R (S := ball 0 2) isBounded_ball
  have hnorm (x : A) (hx : x ∈ ball (0 : A) τ) : ‖x‖ < τ := by simpa [mem_ball] using hx
  have hsmall (x : A) (hx : x ∈ ball (0 : A) τ) : ‖R‖ * ‖x‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (hnorm x hx).le (norm_nonneg R)).trans hR
  let I := ContinuousLinearMap.id ℝ A
  have he : ∀ x ∈ ball (0 : A) τ, ∀ y ∈ closedBall (0 : A) 1, pair x y ∈ ball (0 : Domain A A) 2 := by
    intro x hx y hy
    simp only [mem_closedBall, dist_zero_right] at hy
    rw [mem_ball, dist_zero_right, pair_norm]
    linarith [hnorm x hx]
  have hnear (x : A) (hx : x ∈ ball (0 : A) τ) (y : A) (_ : y ∈ closedBall (0 : A) 1) :
      ‖I - I.comp (Dy (equation R) x y)‖ ≤ 1 / 2 := by
    simp only [equation_dy, I, ContinuousLinearMap.id_comp, sub_add_cancel_left, norm_neg]
    exact (R.le_opNorm x).trans (hsmall x hx)
  have hc (x : A) (hx : x ∈ ball (0 : A) τ) : ‖I (equation R (pair x 0))‖ ≤ (1 - 1 / 2) * 1 := by
    change ‖(0 : A) + x + R x 0‖ ≤ _
    rw [map_zero, zero_add, add_zero]
    linarith [hnorm x hx]
  obtain ⟨B, hb, _, hs, _, hm⟩ := implicit_ball 0 τ 0 (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) isOpen_univ (fun _ _ _ _ => mem_univ _)
    (by simp) (equation_smooth R).contDiffOn I I (fun _ => rfl) (fun _ => rfl) M
    (fun j _ _ x hx y hy => hM j _ (he x hx y hy)) hnear hc
  refine ⟨B, hs, fun x hx => ⟨(hb x hx).2.1, equation_small (hsmall x hx) (hb x hx).2.1⟩, ?_⟩
  rintro (_ | m)
  · refine ⟨1, fun h hh => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    simpa [mem_closedBall] using (hb h hh).1
  · exact ⟨_, hm _ (Nat.succ_pos m) (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)⟩

end Hilbert

end Curvature
