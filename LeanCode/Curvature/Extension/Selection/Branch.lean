import Curvature.Extension.Selection.Equation

/-!
# The branch for a translated inverse

The Banach space argument of `st:classical-extension:selection`. The
translation is included in the radius restriction but does not enter
the size bound for the correction. All orders refer to the same map.
-/

open Metric Set Curvature.Calculus Curvature.Hilbert.ImplicitBall
open scoped ContDiff

noncomputable section

namespace Curvature.Extension.Selection

variable {H P Z Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {τ K : ℝ} {M : ℕ → ℝ}
    {Q : H → Y →L[ℝ] Z} {F : Domain Z P → Y}

def window (H P : Type*) [NormedAddCommGroup H] [NormedAddCommGroup P]
    (τ K : ℝ) (M : ℕ → ℝ) : Set (Parameters H P) := ball 0 (2 * threshold τ K M)

def Solves (Q : H → Y →L[ℝ] Z) (F : Domain Z P → Y) (p : Parameters H P) (z : Z) :=
  z = Q p.fst (F (pair z p.snd))

theorem solves_iff {p : Parameters H P} {z : Z} :
    Solves Q F p z ↔ equation Q F (pair p z) = 0 := by
  rw [equation_pair, sub_eq_zero]; rfl

theorem solve_bound (hs : Sizes τ K M) (hq : OperatorBounds Q K) (hf : MapBounds F τ M)
    (hd : Dx F 0 0 = 0) {p : Parameters H P} {z : Z} (hp : p ∈ window H P τ K M)
    (hz : z ∈ closedBall 0 (radius τ K M)) (he : Solves Q F p z) :
    ‖z‖ ≤ 4 / 3 * K * M 1 * ‖p.snd‖ ∧ 4 / 3 * K * M 1 * ‖p.snd‖ ≤ radius τ K M / 3 := by
  have hp' := Sizes.seed_small hp
  have hz' := mem_closedBall_self (x := (0 : Z)) hs.radius_pos.le
  have h₀ := residual_zero hs hf hp'
  have hl := residual_lipschitz hs hf hd hp' hz hz'
  rw [sub_zero] at hl
  have h₁ : ‖z‖ ≤ K * ‖F (pair z p.snd)‖ :=
    (congrArg norm he).le.trans (((Q p.fst).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hq.norm _) (norm_nonneg _)))
  have ht := norm_sub_norm_le (F (pair z p.snd)) (F (pair 0 p.snd))
  have hb : ‖z‖ ≤ K * (1 / (4 * K) * ‖z‖ + M 1 * ‖p.snd‖) :=
    h₁.trans (mul_le_mul_of_nonneg_left (by linarith) hs.K_pos.le)
  rw [mul_add, ← mul_assoc, hs.shrink] at hb
  constructor <;> linarith [hs.scaled_seed hp']

/-- The selected map is a total representative on the parameter space.
All claims are restricted to the indicated open sum-norm ball. -/
structure IsBranch (Q : H → Y →L[ℝ] Z) (F : Domain Z P → Y) (τ K : ℝ) (M : ℕ → ℝ)
    (s : Parameters H P → Z) : Prop where
  smooth : ContDiffOn ℝ ∞ s (window H P τ K M)
  bounded : BoundedJets s (window H P τ K M)
  mem : ∀ p ∈ window H P τ K M, s p ∈ closedBall 0 (radius τ K M)
  solves : ∀ p ∈ window H P τ K M, Solves Q F p (s p)
  unique : ∀ p ∈ window H P τ K M, ∀ z ∈ closedBall 0 (radius τ K M), Solves Q F p z → z = s p
  estimate : ∀ p ∈ window H P τ K M, ‖s p‖ ≤ 4 / 3 * K * M 1 * ‖p.snd‖ ∧
    4 / 3 * K * M 1 * ‖p.snd‖ ≤ radius τ K M / 3

theorem select_branch [CompleteSpace H] [CompleteSpace P] [CompleteSpace Z]
    (hs : Sizes τ K M) (hq : OperatorBounds Q K) (hf : MapBounds F τ M) (hd : Dx F 0 0 = 0) :
    ∃ s, IsBranch Q F τ K M s := by
  obtain ⟨hc, N, hn⟩ := equation_regular hq hf
  let I := ContinuousLinearMap.id ℝ Z
  have hnear (p : Parameters H P) (hp : p ∈ window H P τ K M)
      (z : Z) (hz : z ∈ closedBall 0 (radius τ K M)) :
      ‖I - I.comp (Dy (equation Q F) p z)‖ ≤ 1 / 4 := by
    rw [equation_dy hs hq hf hp hz, ContinuousLinearMap.id_comp, sub_sub_cancel]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hq.norm _) (residual_dx hs hf hd (Sizes.seed_small hp) hz)
        (norm_nonneg _) hs.K_pos.le).trans_eq hs.shrink)
  have hc₀ (p : Parameters H P) (hp : p ∈ window H P τ K M) :
      ‖I (equation Q F (pair p 0))‖ ≤ (1 - 1 / 4) * radius τ K M := by
    rw [equation_pair, ContinuousLinearMap.id_apply, zero_sub, norm_neg]
    refine ((Q p.fst).le_opNorm _).trans ((mul_le_mul (hq.norm _)
      (residual_zero hs hf (Sizes.seed_small hp)) (norm_nonneg _) hs.K_pos.le).trans ?_)
    rw [← mul_assoc]
    linarith [hs.scaled_seed (Sizes.seed_small hp), hs.radius_pos]
  obtain ⟨s, he, _, hsm, _, hder⟩ := Hilbert.implicit_ball 0 (2 * threshold τ K M) 0
    hs.radius_pos (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) isOpen_ball
    (fun _ hp _ hz => box_subset hs hp hz) (by simp) hc I I (fun _ => rfl) (fun _ => rfl)
    N (fun j _ _ _ hp _ hz => hn j _ (box_subset hs hp hz)) hnear hc₀
  refine ⟨s, hsm, ?_, fun _ hp => (he _ hp).1, fun _ hp => solves_iff.mpr (he _ hp).2.1,
    fun _ hp _ hz hsol => (he _ hp).2.2 _ hz (solves_iff.mp hsol),
    fun _ hp => solve_bound hs hq hf hd hp (he _ hp).1 (solves_iff.mpr (he _ hp).2.1)⟩
  refine ⟨fun n => if n = 0 then radius τ K M else
    constant (‖I‖ / (1 - 1 / 4)) N n, fun n p hp => ?_⟩
  dsimp only
  split
  next hzero =>
    subst n
    rw [norm_iteratedFDeriv_zero]
    simpa [mem_closedBall] using (he _ hp).1
  next hpos =>
    exact hder n (by omega) (ENat.natCast_le_of_coe_top_le_withTop le_rfl _) p hp

end Curvature.Extension.Selection
