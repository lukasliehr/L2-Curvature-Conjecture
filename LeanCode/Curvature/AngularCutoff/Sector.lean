import Curvature.AngularCutoff.Arcs
import Curvature.AngularCutoff.Background

/-!
# Interior and exterior cutoffs and chordal caps

Definition `st:angular:sector-def`. The normal product is `ℝ × ℝ³`, with the
normal label as second projection and `∂ₜ = nT` along the first factor. The
radial cutoff is locally constant near the axis and is a composition with the
smooth length elsewhere. For a cap, the squared length of the chord point is
bounded below and its normalization runs on the minor arc.
-/

open Filter Metric Set
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace Curvature.AngularCutoff.Sector
open Angular (Sphere Space roundAngle)
open Arcs (segment normalized)

/-- The fixed transition function `ψ`. -/
structure Transition where
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  mem : ∀ s, toFun s ∈ Icc (0 : ℝ) 1
  one : ∀ s ≤ 1, toFun s = 1
  zero : ∀ s, 2 ≤ s → toFun s = 0

/-- The quotient of exponential glue functions is a transition function. -/
def transition : Transition where
  toFun s := expNegInvGlue (2 - s) / (expNegInvGlue (2 - s) + expNegInvGlue (s - 1))
  smooth := by
    have h₁ : ContDiff ℝ ∞ fun s : ℝ => expNegInvGlue (2 - s) :=
      expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
    have h₂ : ContDiff ℝ ∞ fun s : ℝ => expNegInvGlue (s - 1) :=
      expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
    refine h₁.div (h₁.add h₂) fun s => ne_of_gt ?_
    rcases lt_or_ge s 2 with h | h
    · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (by linarith))
        (expNegInvGlue.nonneg _)
    · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _)
        (expNegInvGlue.pos_of_pos (by linarith))
  mem s := by
    have h₁ := expNegInvGlue.nonneg (2 - s)
    have h₂ := expNegInvGlue.nonneg (s - 1)
    exact ⟨div_nonneg h₁ (add_nonneg h₁ h₂),
      div_le_one_of_le₀ (le_add_of_nonneg_right h₂) (add_nonneg h₁ h₂)⟩
  one s hs := by
    rw [expNegInvGlue.zero_of_nonpos (by linarith : s - 1 ≤ 0), add_zero,
      div_self (expNegInvGlue.pos_of_pos (by linarith)).ne']
  zero s hs := by rw [expNegInvGlue.zero_of_nonpos (by linarith : 2 - s ≤ 0), zero_div]

/-- The label regions `K_r` and `X_r` of the normal product. -/
def inner (r : ℝ) : Set (ℝ × Space) := {p | ‖p.2‖ ≤ r}
def outer (r : ℝ) : Set (ℝ × Space) := {p | r ≤ ‖p.2‖}

/-- The two cutoffs. -/
def interior (ψ : Transition) (R : ℝ) (p : ℝ × Space) : ℝ := ψ.toFun (‖p.2‖ / R)
def exterior (ψ : Transition) (R : ℝ) (p : ℝ × Space) : ℝ := 1 - interior ψ R p

variable {ψ : Transition} {R : ℝ}

theorem interior_smooth (ψ : Transition) (R : ℝ) : ContDiff ℝ ∞ (interior ψ R) := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  by_cases hp : p.2 = 0
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    have hc : Tendsto (fun q : ℝ × Space => ‖q.2‖ / R) (𝓝 p) (𝓝 0) := by
      have h := (continuous_snd.norm.div_const R).tendsto p
      rwa [hp, norm_zero, zero_div] at h
    filter_upwards [hc.eventually (gt_mem_nhds zero_lt_one)] with q hq
    exact ψ.one _ hq.le
  · exact ψ.smooth.contDiffAt.comp p ((contDiffAt_snd.norm ℝ hp).div_const R)

/-- Part (1). The derivative along `T` vanishes for every lapse, also for the
one-sided derivative at the caps of a time slab. -/
theorem partition (ψ : Transition) (hR : 0 < R) {ϱ : ℝ} (hϱ : 2 * R ≤ ϱ) :
    ContDiff ℝ ∞ (interior ψ R) ∧ ContDiff ℝ ∞ (exterior ψ R) ∧
    (∀ p, interior ψ R p ∈ Icc (0 : ℝ) 1 ∧ exterior ψ R p ∈ Icc (0 : ℝ) 1 ∧
      interior ψ R p + exterior ψ R p = 1) ∧
    tsupport (interior ψ R) ⊆ inner (2 * R) ∧ inner (2 * R) ⊆ inner ϱ ∧
    tsupport (exterior ψ R) ⊆ outer R ∧
    (∀ p q : ℝ × Space, ‖p.2‖ = ‖q.2‖ → interior ψ R p = interior ψ R q) ∧
    (∀ (p : ℝ × Space) (n : ℝ), fderiv ℝ (interior ψ R) p (n⁻¹, 0) = 0) ∧
    ∀ {t : ℝ}, 0 < t → ∀ p ∈ Icc 0 t ×ˢ (univ : Set Space), ∀ n : ℝ,
      fderivWithin ℝ (interior ψ R) (Icc 0 t ×ˢ univ) p (n⁻¹, 0) = 0 := by
  have hs := interior_smooth ψ R
  have hc {r : ℝ} : IsClosed (inner r) := isClosed_le continuous_snd.norm continuous_const
  have ho {r : ℝ} : IsClosed (outer r) := isClosed_le continuous_const continuous_snd.norm
  have hT (p : ℝ × Space) (n : ℝ) : fderiv ℝ (interior ψ R) p (n⁻¹, 0) = 0 := by
    have hd := (hs.differentiable (by simp) p).hasFDerivAt
    have hl : HasDerivAt (fun s : ℝ => p + s • ((n⁻¹, 0) : ℝ × Space)) (n⁻¹, 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((n⁻¹, 0) : ℝ × Space)).const_add p
    have h := HasFDerivAt.comp_hasDerivAt (l := interior ψ R) (0 : ℝ)
      (by simpa using hd) hl
    have he : interior ψ R ∘ (fun s : ℝ => p + s • ((n⁻¹, 0) : ℝ × Space)) =
        fun _ => interior ψ R p := by
      funext s
      simp [interior]
    rw [he] at h
    exact h.unique (hasDerivAt_const _ _)
  refine ⟨hs, contDiff_const.sub hs, fun p => ⟨ψ.mem _, ?_, add_sub_cancel _ _⟩, ?_, ?_, ?_,
    fun p q h => by rw [interior, interior, h], hT, fun ht p hp n => ?_⟩
  · obtain ⟨h₀, h₁⟩ := ψ.mem (‖p.2‖ / R)
    exact ⟨sub_nonneg.mpr h₁, sub_le_self _ h₀⟩
  · refine closure_minimal (fun p hp => ?_) hc
    by_contra h
    exact hp (ψ.zero _ ((le_div_iff₀ hR).mpr (not_le.mp h).le))
  · exact fun p (hp : _ ≤ _) => hp.trans hϱ
  · refine closure_minimal (fun p hp => ?_) ho
    by_contra h
    refine hp ?_
    rw [exterior, interior, ψ.one _ ((div_le_one hR).mpr (not_le.mp h).le), sub_self]
  · rw [fderivWithin_eq_fderiv _ (hs.differentiable (by simp) p), hT]
    exact ((uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ) p hp

/-- The chordal cap `B(ν,δ)`. -/
def cap (ν : Sphere) (δ : ℝ) : Set Sphere := {w | ‖w.val - ν.val‖ ≤ δ}

theorem cap_eq (ν : Sphere) (δ : ℝ) : cap ν δ = closedBall ν δ := by
  ext w
  rw [mem_closedBall, Subtype.dist_eq, dist_eq_norm]
  rfl

/-- Part (2). The point of the chord from `ν` to `w` and its normalization on
the minor arc, which is constant for `ν = w`. -/
theorem caps {ν w : Sphere} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hw : w ∈ cap ν δ) :
    (∀ s ∈ Icc (0 : ℝ) 1, segment ν w s = ν.val + s • (w.val - ν.val) ∧
      √(1 - δ ^ 2 / 4) ≤ ‖segment ν w s‖ ∧ 0 < ‖segment ν w s‖ ∧
      normalized ν w s = ‖segment ν w s‖⁻¹ • segment ν w s ∧
      ‖normalized ν w s - ν.val‖ ≤ ‖w.val - ν.val‖ ∧
      ‖normalized ν w s - w.val‖ ≤ ‖w.val - ν.val‖) ∧
    (ν = w → ∀ s, normalized ν w s = ν.val) ∧
    ∃ (e : Angular.planeAt ν) (c : ℝ → Sphere), ‖e‖ = 1 ∧
      (∀ t, (c t).val = Real.cos t • ν.val + Real.sin t • e.val) ∧
      c 0 = ν ∧ c (roundAngle ν w) = w ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∃ r ∈ Icc 0 (roundAngle ν w), (c r).val = normalized ν w s := by
  have hd : ‖w.val - ν.val‖ < 2 := lt_of_le_of_lt (show _ ≤ δ from hw) (by linarith)
  refine ⟨fun s hs => ⟨Arcs.segment_eq ν w s, ?_, Arcs.segment_pos hd s, rfl,
    Arcs.normalized_first hd hs, Arcs.normalized_second hd hs⟩, ?_, ?_⟩
  · refine (Real.sqrt_le_left (norm_nonneg _)).mpr (le_trans ?_ (Arcs.segment_lower ν w s))
    have h := pow_le_pow_left₀ (norm_nonneg _) (show ‖w.val - ν.val‖ ≤ δ from hw) 2
    linarith
  · rintro rfl s
    have hq : segment ν ν s = ν.val := by rw [Arcs.segment_eq, sub_self, smul_zero, add_zero]
    rw [normalized, hq, norm_eq_of_mem_sphere, inv_one, one_smul]
  · obtain ⟨-, -, e, c, he, hc, h₀, h₁, -, -, -, h⟩ := Arcs.arcs ν w
    exact ⟨e, c, he, hc, h₀, h₁, fun s hs => (h hd s hs).2.1⟩

end Curvature.AngularCutoff.Sector
