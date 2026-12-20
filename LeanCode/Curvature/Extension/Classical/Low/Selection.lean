import Curvature.Extension.Classical.Low.Bounds
import Curvature.Extension.Classical.Residual.Derivative
import Curvature.Extension.Classical.Sign
import Curvature.Extension.Radial.RightInverse.Sign

/-!
# One selection for the concrete translated right inverse

Proposition 42.6 (`st:classical-extension:selection`). `Estimates`
contains just the numerical choices and bounds in the preceding lemmas.
Their simultaneous existence is proved before the data are introduced.
-/

open Filter Metric Set Curvature.Extension.Selection Curvature.Calculus
open Curvature.Hilbert.ImplicitBall (pair)
open scoped ContDiff
noncomputable section

namespace Curvature.Extension.Classical.Low

open Residual
open scoped Curvature.Extension.Radial.RightInverse
attribute [local instance] inputSpace correctionReal pairReal sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 900000

abbrev Param := Parameters Radial.X P
abbrev paramSpace : NormedSpace ℝ Param := inferInstance
attribute [local instance] paramSpace

structure Estimates (c : Choices) (K : ℝ) (M : ℕ → ℝ) : Prop where
  sizes : Sizes τ K M
  inv : OperatorBounds (Radial.Q c.transition) K
  joined : MapBounds J τ M
  phi : MapBounds Phi τ M
  residual : MapBounds F τ M

theorem estimates_exist (c : Choices) : ∃ K M, Estimates c K M := by
  obtain ⟨K,hK,hQ⟩ := operator_bound c.transition
  obtain ⟨M,hM,hJ,hPhi,hF⟩ := common_bounds
  exact ⟨K,M,⟨τ_pos,hK,fun i _ => hM i⟩,hQ,hJ,hPhi,hF⟩

abbrev admissible (K : ℝ) (M : ℕ → ℝ) := window Radial.X P τ K M
abbrev Branch (c : Choices) (K : ℝ) (M : ℕ → ℝ) :=
  IsBranch (Radial.Q c.transition) F τ K M

variable {c : Choices} {K : ℝ} {M : ℕ → ℝ} {s : Param → Correction}

theorem branch_exists (h : Estimates c K M) : ∃ s, Branch c K M s :=
  select_branch h.sizes h.inv h.residual Dx_F_zero

private theorem sign_F (z : Correction) (p : P) (h : pair z p ∈ ball (0 : Input) τ) :
    F (pair (signCorrection z) (signP p)) = signY (F (pair z p)) := by
  rw [← F_sign h]
  rfl

private theorem sign_J (z : Correction) (p : P) (h : pair z p ∈ ball (0 : Input) τ) :
    J (pair (signCorrection z) (signP p)) = signP (J (pair z p)) := by
  rw [← J_sign h]
  rfl

theorem sign_rule (h : Estimates c K M) (b : Branch c K M s)
    {t : X} {p : P} (hp : pair t p ∈ admissible K M) :
    pair t (signP p) ∈ admissible K M ∧ s (pair t (signP p)) = signCorrection (s (pair t p)) ∧
    joined J s (pair t (signP p)) = signP (joined J s (pair t p)) :=
  b.symmetry (J := J) (t := t) (p := p) h.sizes signP signCorrection signY norm_signP norm_signCorrection
    (Radial.Q_sign c.transition) sign_F sign_J hp

theorem zero_seed (h : Estimates c K M) (b : Branch c K M s)
    {t : X} (hp : pair t (0 : P) ∈ admissible K M) :
    s (pair t 0) = 0 ∧ joined J s (pair t 0) = 0 :=
  ⟨b.empty_seed hp, b.empty_joined h.joined hp⟩

theorem on_closed_ball (h : Estimates c K M) (b : Branch c K M s)
    {p : P} (hp : p ∈ closedBall 0 (threshold τ K M)) :
    selected s p ∈ closedBall 0 (Selection.radius τ K M) ∧
    selected s p = Radial.Q c.transition 0 (F (pair (selected s p) p)) ∧
    ∀ z ∈ closedBall 0 (Selection.radius τ K M), z = Radial.Q c.transition 0 (F (pair z p)) →
      z = selected s p :=
  b.at_zero_translation h.sizes hp

theorem contraction (h : Estimates c K M) {t : X} {p : P} (hp : pair t p ∈ admissible K M) :
    ‖F (pair 0 p)‖ ≤ M 1 * ‖p‖ ∧
    ∀ z ∈ closedBall 0 (Selection.radius τ K M), ∀ w ∈ closedBall 0 (Selection.radius τ K M),
      ‖F (pair z p) - F (pair w p)‖ ≤ 1 / (4 * K) * ‖z - w‖ :=
  ⟨residual_zero (p := p) (F := F) h.sizes h.residual (Sizes.seed_small hp),
    fun _ hz _ hw => residual_lipschitz (p := p) (F := F) h.sizes h.residual Dx_F_zero (Sizes.seed_small hp) hz hw⟩

/-- Existence, uniqueness and the numerical estimate on the open window
are the fields of `IsBranch`. Both smooth maps use this same branch. -/
theorem selection (h : Estimates c K M) :
    ∃ s, Branch c K M s ∧ ContDiffOn ℝ ∞ (joined J s) (admissible K M) ∧
      BoundedJets (joined J s) (admissible K M) ∧
      (∀ t, pair t (0 : P) ∈ admissible K M →
        s (pair t 0) = 0 ∧ joined J s (pair t 0) = 0) ∧
      ∀ t p, pair t p ∈ admissible K M →
        pair t (signP p) ∈ admissible K M ∧
        s (pair t (signP p)) = signCorrection (s (pair t p)) ∧
        joined J s (pair t (signP p)) = signP (joined J s (pair t p)) := by
  obtain ⟨s,b⟩ := branch_exists h
  obtain ⟨hj,bj⟩ := b.joined_regular h.sizes h.joined
  exact ⟨s,b,hj,bj,fun _ => zero_seed h b, fun _ _ => sign_rule h b⟩

end Curvature.Extension.Classical.Low
