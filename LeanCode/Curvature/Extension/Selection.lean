import Curvature.Extension.Selection.Branch

/-!
# Uniqueness, regularity and naturality of the selected fields

`st:classical-extension:selection`. The branch on the closed seed ball
is the restriction at zero translation. Only the single correction ball
selected beforehand is used. Pointwise uniqueness also compares two
numerical choices on their common domain.
-/

open Metric Set Curvature.Calculus Curvature.Hilbert.ImplicitBall
open scoped ContDiff
noncomputable section

namespace Curvature.Extension.Selection

variable {H P Z Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {τ K : ℝ} {M : ℕ → ℝ}
    {Q : H → Y →L[ℝ] Z} {F : Domain Z P → Y} {J : Domain Z P → P}
    {s : Parameters H P → Z}

def selected (s : Parameters H P → Z) (p : P) := s (pair 0 p)

def joined (J : Domain Z P → P) (s : Parameters H P → Z) (p : Parameters H P) :=
  J (pair (s p) p.snd)

namespace IsBranch

variable (b : IsBranch Q F τ K M s)
include b

theorem at_zero_translation (hs : Sizes τ K M) {p : P} (hp : p ∈ closedBall 0 (threshold τ K M)) :
    selected s p ∈ closedBall 0 (radius τ K M) ∧ selected s p = Q 0 (F (pair (selected s p) p)) ∧
    ∀ z ∈ closedBall 0 (radius τ K M), z = Q 0 (F (pair z p)) → z = selected s p :=
  ⟨b.mem _ (hs.shifted hp), b.solves _ (hs.shifted hp), b.unique _ (hs.shifted hp)⟩

theorem independent {τ' K' : ℝ} {M' : ℕ → ℝ} {s' : Parameters H P → Z}
    (b' : IsBranch Q F τ' K' M' s') {p : Parameters H P}
    (hp : p ∈ window H P τ K M) (hp' : p ∈ window H P τ' K' M') : s p = s' p := by
  rcases le_total (radius τ K M) (radius τ' K' M') with hl | hl
  · exact b'.unique _ hp' _ (closedBall_subset_closedBall hl (b.mem _ hp)) (b.solves _ hp)
  · exact (b.unique _ hp _ (closedBall_subset_closedBall hl (b'.mem _ hp')) (b'.solves _ hp')).symm

theorem empty_seed {t : H} (hp : pair t (0 : P) ∈ window H P τ K M) :
    s (pair t 0) = 0 := by
  have he := (b.estimate _ hp).1
  change ‖s (pair t (0 : P))‖ ≤ 4 / 3 * K * M 1 * ‖(0 : P)‖ at he
  simpa using he

theorem empty_joined (hj : MapBounds J τ M) {t : H} (hp : pair t (0 : P) ∈ window H P τ K M) :
    joined J s (pair t 0) = 0 := by
  rw [joined, b.empty_seed hp]
  exact hj.zero

theorem input_regular (hs : Sizes τ K M) :
    let a := fun p : Parameters H P => pair (s p) p.snd
    MapsTo a (window H P τ K M) (ball 0 τ) ∧
    ContDiffOn ℝ ∞ a (window H P τ K M) ∧ BoundedJets a (window H P τ K M) := by
  let W := window H P τ K M
  have ho : IsOpen W := isOpen_ball
  have hb : Bornology.IsBounded W := isBounded_ball
  refine ⟨fun p hp => hs.in_domain (Sizes.seed_small hp) (b.mem p hp), ?_⟩
  let A := horizontal Z P
  let B := (vertical Z P).comp (WithLp.sndL 1 ℝ H P)
  have hc : Bornology.IsBounded (s '' W) := isBounded_closedBall.subset (image_subset_iff.mpr b.mem)
  obtain ⟨ha, ba⟩ := BoundedJets.comp ho isOpen_univ (Subset.refl _) A.contDiff.contDiffOn
    b.smooth (fun _ _ => mem_univ _) (BoundedJets.linear hc A) b.bounded
  have he : (fun p : Parameters H P => pair (s p) p.snd) = A ∘ s + (B : Parameters H P → Domain Z P) :=
    funext fun _ => pair_eq _ _
  rw [he]
  exact ⟨ha.add B.contDiff.contDiffOn, BoundedJets.add ho (Subset.refl _) ha
    B.contDiff.contDiffOn ba (BoundedJets.linear hb B)⟩

theorem joined_regular (hs : Sizes τ K M) (hj : MapBounds J τ M) :
    ContDiffOn ℝ ∞ (joined J s) (window H P τ K M) ∧
    BoundedJets (joined J s) (window H P τ K M) := by
  obtain ⟨hm, ha, ba⟩ := b.input_regular hs
  exact BoundedJets.comp isOpen_ball isOpen_ball (Subset.refl _) hj.smooth ha hm
    (hj.bounded.mono hm.image_subset) ba

/-- Apply with the sign changes on the second slots. -/
theorem symmetry (hs : Sizes τ K M) (σ : P → P) (ρ : Z → Z) (υ : Y → Y)
    (hσ : ∀ p, ‖σ p‖ = ‖p‖) (hρ : ∀ z, ‖ρ z‖ = ‖z‖)
    (hQ : ∀ t y, Q t (υ y) = ρ (Q t y))
    (hF : ∀ z p, pair z p ∈ ball 0 τ → F (pair (ρ z) (σ p)) = υ (F (pair z p)))
    (hJ : ∀ z p, pair z p ∈ ball 0 τ → J (pair (ρ z) (σ p)) = σ (J (pair z p)))
    {t : H} {p : P} (hp : pair t p ∈ window H P τ K M) :
    pair t (σ p) ∈ window H P τ K M ∧ s (pair t (σ p)) = ρ (s (pair t p)) ∧
    joined J s (pair t (σ p)) = σ (joined J s (pair t p)) := by
  have hp' : pair t (σ p) ∈ window H P τ K M := by
    simpa only [window, mem_ball, dist_zero_right, pair_norm, hσ] using hp
  have hz : ρ (s (pair t p)) ∈ closedBall 0 (radius τ K M) := by
    simpa only [mem_closedBall, dist_zero_right, hρ] using b.mem _ hp
  have hm : pair (s (pair t p)) p ∈ ball 0 τ := (b.input_regular hs).1 hp
  have he : s (pair t (σ p)) = ρ (s (pair t p)) := by
    symm
    apply b.unique _ hp' _ hz
    change ρ (s (pair t p)) = Q t (F (pair (ρ (s (pair t p))) (σ p)))
    rw [hF _ _ hm, hQ]
    exact congrArg ρ (b.solves _ hp)
  refine ⟨hp', he, ?_⟩
  rw [joined, he]
  exact hJ _ _ hm

end IsBranch

end Curvature.Extension.Selection
