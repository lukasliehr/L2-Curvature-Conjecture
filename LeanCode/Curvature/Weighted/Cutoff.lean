import Curvature.Sobolev.Cutoff
import Curvature.Sobolev.Fourier

/-!
# Radial cutoffs and the fixed unit scale

Lemma 5.6, `st:fm005-1:cutoffs`, and Definition 5.11,
`st:weighted:partition`. The same radial cutoff is used for every
truncation, including the dyadic sequence.
-/

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Weighted

abbrev X := Sobolev.Domain 3

/-- The transition from zero inside one radius to one outside the other. -/
def outward (a b : ℝ) (c x : X) :=
  Real.smoothTransition ((‖x - c‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))

theorem outward_smooth (a b : ℝ) (c : X) : ContDiff ℝ ∞ (outward a b c) :=
  Real.smoothTransition.contDiff.comp
    ((((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).div_const _)

theorem outward_range (a b : ℝ) (c x : X) : outward a b c x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

variable {a₀ a b b₀ : ℝ} {c x : X}

theorem outward_zero (ha : 0 ≤ a) (hab : a < b) (hx : ‖x - c‖ ≤ a) :
    outward a b c x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((sq_le_sq₀ (norm_nonneg _) ha).mpr hx))
    (sub_nonneg.mpr ((sq_le_sq₀ ha (ha.trans hab.le)).mpr hab.le))

theorem outward_one (ha : 0 ≤ a) (hab : a < b) (hx : b ≤ ‖x - c‖) :
    outward a b c x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (sub_pos.mpr ((sq_lt_sq₀ ha (ha.trans hab.le)).mpr hab)), one_mul]
  exact sub_le_sub_right ((sq_le_sq₀ (ha.trans hab.le) (norm_nonneg _)).mpr hx) _

/-- Radial plateaus with strictly larger open neighbourhoods on both sides. -/
theorem annular_cutoff (ha₀ : 0 < a₀) (ha : a₀ < a) (hab : a < b) (hb : b < b₀) (c : X) :
    ∃ η : X → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ {x | a₀ < ‖x - c‖ ∧ ‖x - c‖ < b₀} ∧
      (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧ (∀ x y, ‖x - c‖ = ‖y - c‖ → η x = η y) ∧
      ∀ᶠ x in 𝓝ˢ {x | a ≤ ‖x - c‖ ∧ ‖x - c‖ ≤ b}, η x = 1 := by
  obtain ⟨a₁, ha₁, h₁⟩ := exists_between ha
  obtain ⟨a₂, ha₂, h₂⟩ := exists_between h₁
  obtain ⟨b₁, hb₁, h₃⟩ := exists_between hb
  obtain ⟨b₂, hb₂, h₄⟩ := exists_between hb₁
  have ha₁' := (ha₀.trans ha₁).le
  have hb₂' := (((ha₀.trans ha).trans hab).trans hb₂).le
  let η : X → ℝ := fun x => outward a₁ a₂ c x * (1 - outward b₂ b₁ c x)
  let A := {x : X | a₁ ≤ ‖x - c‖ ∧ ‖x - c‖ ≤ b₁}
  have hs : tsupport η ⊆ A := by
    refine closure_minimal ?_ (isClosed_Icc.preimage
      (show Continuous (fun x : X => ‖x - c‖) by fun_prop))
    intro x hx
    constructor
    · by_contra! h
      exact hx (mul_eq_zero_of_left (outward_zero ha₁' ha₂ h.le) _)
    · by_contra! h
      exact hx (mul_eq_zero_of_right _ (sub_eq_zero.mpr (outward_one hb₂' h₄ h.le).symm))
  have hc : HasCompactSupport η :=
    (isCompact_closedBall c b₁).of_isClosed_subset (isClosed_tsupport _)
      (hs.trans fun _ hx => mem_closedBall_iff_norm.mpr hx.2)
  refine ⟨η, (outward_smooth _ _ c).mul (contDiff_const.sub (outward_smooth _ _ c)), hc,
    hs.trans (fun _ hx => ⟨ha₁.trans_le hx.1, hx.2.trans_lt h₃⟩), ?_, ?_, ?_⟩
  · intro x
    obtain ⟨hp, hq⟩ := outward_range a₁ a₂ c x
    obtain ⟨hr, ht⟩ := outward_range b₂ b₁ c x
    exact ⟨mul_nonneg hp (sub_nonneg.mpr ht), mul_le_one₀ hq (sub_nonneg.mpr ht)
      (sub_le_self _ hr)⟩
  · intro x y he
    simp only [η, outward, he]
  · have ho : IsOpen {x : X | a₂ < ‖x - c‖ ∧ ‖x - c‖ < b₂} :=
      isOpen_Ioo.preimage (show Continuous (fun x : X => ‖x - c‖) by fun_prop)
    have hsub : {x : X | a ≤ ‖x - c‖ ∧ ‖x - c‖ ≤ b} ⊆
        {x : X | a₂ < ‖x - c‖ ∧ ‖x - c‖ < b₂} :=
      fun x hx => ⟨h₂.trans_le hx.1, hx.2.trans_lt hb₂⟩
    filter_upwards [ho.mem_nhdsSet.mpr hsub] with x hx
    dsimp only [η]
    rw [outward_one ha₁' ha₂ hx.1.le, outward_zero hb₂' h₄ hx.2.le, sub_zero, mul_one]

/-- The previously constructed smooth cutoff has all the requested radial properties. -/
def θ : X → ℝ := Sobolev.cutoff

theorem unit_cutoff : ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x y, ‖x‖ ≤ ‖y‖ → θ y ≤ θ x) ∧
    (∀ x, ‖x‖ ≤ 1 → θ x = 1) ∧ (∀ x, 2 ≤ ‖x‖ → θ x = 0) := by
  refine ⟨Sobolev.cutoff_smooth, Sobolev.cutoff_compact,
    fun x => ⟨Sobolev.cutoff_nonneg x, Sobolev.cutoff_le_one x⟩, ?_,
    fun _ => Sobolev.cutoff_one, fun _ => Sobolev.cutoff_zero⟩
  intro x y hxy
  exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right
    (sub_le_sub_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hxy) _) (by norm_num))

/-- The unit function is fixed before the choice of the scale. -/
def truncation (L : ℝ) (x : X) := θ (L⁻¹ • x)

theorem truncation_properties {L : ℝ} (hL : 0 < L) :
    ContDiff ℝ ∞ (truncation L) ∧ HasCompactSupport (truncation L) ∧
    (∀ x, truncation L x ∈ Icc (0 : ℝ) 1) ∧
    (∀ x, ‖x‖ ≤ L → truncation L x = 1) ∧
    (∀ x, 2 * L ≤ ‖x‖ → truncation L x = 0) := by
  have hz (x : X) (hx : 2 * L ≤ ‖x‖) : truncation L x = 0 := by
    apply Sobolev.cutoff_zero
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), le_inv_mul_iff₀ hL, mul_comm L]
    exact hx
  refine ⟨unit_cutoff.1.comp (by fun_prop), ?_, fun _ =>
    unit_cutoff.2.2.1 _, fun _ => Sobolev.cutoff_scaled_one hL, hz⟩
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * L)) ?_
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h => hx (hz x h.le)

def dyadicTruncation (n : ℕ) : X → ℝ := truncation (2 ^ n)

end Curvature.Weighted
