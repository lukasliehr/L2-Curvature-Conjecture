import Curvature.Extension.Selection.Residual
import Curvature.Hilbert.BilinearInverse

/-!
# Smoothness and bounds for the implicit equation

`st:classical-extension:selection`. Separate translation and seed inputs,
and differentiate the equation with respect to the correction only.
-/

open Metric Set Curvature.Calculus Curvature.Hilbert.ImplicitBall
open scoped ContDiff
noncomputable section

namespace Curvature

theorem Calculus.BoundedJets.mono {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {s t : Set E} (hf : BoundedJets f s) (h : t ⊆ s) : BoundedJets f t := by
  obtain ⟨A, hA⟩ := hf
  exact ⟨A, fun j x hx => hA j x (h hx)⟩

theorem Calculus.BoundedJets.neg {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {s : Set E} (hf : BoundedJets f s) : BoundedJets (-f) s := by
  obtain ⟨A, hA⟩ := hf
  refine ⟨A, fun n x hx => ?_⟩
  rw [iteratedFDeriv_neg_apply, norm_neg]
  exact hA n x hx

namespace Extension.Selection

variable {H P Z Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {τ K : ℝ} {M : ℕ → ℝ}
    {Q : H → Y →L[ℝ] Z} {F : Domain Z P → Y}

abbrev Parameters (H P : Type*) := Domain H P
abbrev Total (H P Z : Type*) := Domain (Parameters H P) Z

structure OperatorBounds (Q : H → Y →L[ℝ] Z) (K : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ Q
  bounded : BoundedJets Q univ
  norm : ∀ t, ‖Q t‖ ≤ K

def translation : Total H P Z →L[ℝ] H :=
  (WithLp.fstL 1 ℝ H P).comp (WithLp.fstL 1 ℝ (Parameters H P) Z)

def input : Total H P Z →L[ℝ] Domain Z P :=
  (horizontal Z P).comp (WithLp.sndL 1 ℝ (Parameters H P) Z) +
    (vertical Z P).comp ((WithLp.sndL 1 ℝ H P).comp (WithLp.fstL 1 ℝ (Parameters H P) Z))

theorem input_eq (u : Total H P Z) : input u = pair u.snd u.fst.snd :=
  (pair_eq _ _).symm

theorem input_maps : MapsTo (input : Total H P Z →L[ℝ] Domain Z P) (ball 0 τ) (ball 0 τ) := by
  intro u hu
  rw [mem_ball, dist_zero_right, WithLp.prod_norm_eq_of_L1,
    WithLp.prod_norm_eq_of_L1 u.fst] at hu
  rw [mem_ball, dist_zero_right, input_eq, pair_norm]
  linarith [norm_nonneg u.fst.fst]

def equation (Q : H → Y →L[ℝ] Z) (F : Domain Z P → Y) (u : Total H P Z) : Z :=
  u.snd - Q (translation u) (F (input u))

theorem equation_pair (p : Parameters H P) (z : Z) :
    equation Q F (pair p z) = z - Q p.fst (F (pair z p.snd)) := by
  rw [equation, input_eq]; rfl

theorem equation_regular (hq : OperatorBounds Q K) (hf : MapBounds F τ M) :
    ContDiffOn ℝ ∞ (equation Q F) (ball 0 τ) ∧ BoundedJets (equation Q F) (ball 0 τ) := by
  let L : Total H P Z →L[ℝ] H := translation
  let D : Total H P Z →L[ℝ] Domain Z P := input
  let U := WithLp.sndL 1 ℝ (Parameters H P) Z
  have hb : Bornology.IsBounded (ball (0 : Total H P Z) τ) := isBounded_ball
  obtain ⟨hQ, bQ⟩ := BoundedJets.comp isOpen_ball isOpen_univ (Subset.refl _)
    hq.smooth.contDiffOn L.contDiff.contDiffOn (fun _ _ => mem_univ _)
    (hq.bounded.mono (subset_univ _)) (BoundedJets.linear hb L)
  obtain ⟨hF, bF⟩ := BoundedJets.comp isOpen_ball isOpen_ball (Subset.refl _)
    hf.smooth D.contDiff.contDiffOn input_maps (hf.bounded.mono input_maps.image_subset)
    (BoundedJets.linear hb D)
  have he : equation Q F = (U : Total H P Z → Z) + -(fun t => (Q ∘ L) t ((F ∘ D) t)) := by
    funext t
    exact sub_eq_add_neg _ _
  rw [he]
  exact ⟨U.contDiff.contDiffOn.add (hQ.clm_apply hF).neg, BoundedJets.add isOpen_ball
    (Subset.refl _) U.contDiff.contDiffOn (hQ.clm_apply hF).neg (BoundedJets.linear hb U)
    (BoundedJets.clm_apply isOpen_ball (Subset.refl _) hQ hF bQ bF).neg⟩

omit [NormedSpace ℝ H] [NormedSpace ℝ P] [NormedSpace ℝ Z] in
theorem box_subset (hs : Sizes τ K M) {p : Parameters H P} {z : Z}
    (hp : p ∈ ball 0 (2 * threshold τ K M)) (hz : z ∈ closedBall 0 (radius τ K M)) :
    pair p z ∈ ball 0 τ := by
  rw [mem_ball, dist_zero_right] at hp
  rw [mem_closedBall, dist_zero_right] at hz
  rw [mem_ball, dist_zero_right, pair_norm]
  linarith [hs.threshold_le, hs.radius_lt]

theorem equation_dy (hs : Sizes τ K M) (hq : OperatorBounds Q K) (hf : MapBounds F τ M)
    {p : Parameters H P} {z : Z} (hp : p ∈ ball 0 (2 * threshold τ K M))
    (hz : z ∈ closedBall 0 (radius τ K M)) :
    Dy (equation Q F) p z = ContinuousLinearMap.id ℝ Z - (Q p.fst).comp (Dx F z p.snd) := by
  have he := (equation_regular hq hf).1.contDiffAt (isOpen_ball.mem_nhds (box_subset hs hp hz))
  have hg := hf.smooth.contDiffAt
    (isOpen_ball.mem_nhds (hs.in_domain (Sizes.seed_small hp) hz))
  have h₁ := ((he.differentiableAt (by simp)).hasFDerivAt.comp z (vertical_derivative p z))
  have h₂ := (hasFDerivAt_id (𝕜 := ℝ) z).sub ((Q p.fst).hasFDerivAt.comp z
    ((hg.differentiableAt (by simp)).hasFDerivAt.comp z (horizontal_derivative z p.snd)))
  refine h₁.unique (h₂.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_))
  exact equation_pair _ _

end Extension.Selection

end Curvature
