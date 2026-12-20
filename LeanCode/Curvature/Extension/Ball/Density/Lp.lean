import Curvature.Extension.Ball.Density.Basic

/-!
# The two-reflection operator on Lᵖ classes

Representatives are used only on the open ball and its reflected
images. The measure-zero inner sphere is discarded when proving
independence of representatives. The explicit norm is `1 + 5D`.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Ball.Density

open Sobolev

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f g : Domain d → E} {c : Domain d} {R : ℝ} {p : ℝ≥0∞}

theorem distortion_pos (d : ℕ) (p : ℝ≥0∞) : 0 < distortion d p := by
  unfold distortion
  positivity

theorem M₀_pos (d : ℕ) (p : ℝ≥0∞) : 0 < Cutoff.M₀ d p := by
  have := distortion_pos d p
  unfold Cutoff.M₀
  positivity

theorem glued_ae [NeZero d] {u : Domain d → E} (_hR : 0 < R)
    (hi : EqOn u f (ball c R)) (ho : EqOn u g (shell c R))
    (hz : ∀ x, 5*R/4 ≤ ‖x-c‖ → u x = 0) :
    u =ᵐ[volume] (ball c R).indicator f + (shell c R).indicator g := by
  have hs : ∀ᵐ x ∂volume, ‖x - c‖ ≠ R := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx => by
      simpa [mem_sphere, dist_eq_norm] using not_not.mp hx) (sphere_null c R)
  filter_upwards [hs] with x hx
  rw [Pi.add_apply]
  rcases lt_or_gt_of_ne hx with h|h
  · have hm := mem_ball_iff_norm.mpr h
    rw [indicator_of_mem hm, indicator_of_notMem
      (show x ∉ shell c R from fun hx => h.not_ge hx.1.le), add_zero, hi hm]
  · have hm := mt mem_ball_iff_norm.mp h.le.not_gt
    rw [indicator_of_notMem hm, zero_add]
    rcases lt_or_ge ‖x-c‖ (5*R/4) with h'|h'
    · have hA : x ∈ shell c R := ⟨h,h'⟩
      rw [indicator_of_mem hA, ho hA]
    · rw [indicator_of_notMem (show x ∉ shell c R from fun hx => h'.not_gt hx.2), hz x h']

theorem glued_norm [NeZero d] {u : Domain d → E} (hR : 0 < R) (hp : 1 ≤ p)
    (hi : EqOn u f (ball c R)) (ho : EqOn u g (shell c R))
    (hz : ∀ x, 5*R/4 ≤ ‖x-c‖ → u x = 0)
    (hf : AEStronglyMeasurable f (volume.restrict (ball c R)))
    (hg : AEStronglyMeasurable g (volume.restrict (shell c R))) :
    AEStronglyMeasurable u volume ∧ eLpNorm u p volume ≤
      eLpNorm f p (volume.restrict (ball c R)) + eLpNorm g p (volume.restrict (shell c R)) := by
  have he := glued_ae hR hi ho hz
  have h₁ := (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr hf
  have h₂ := (aestronglyMeasurable_indicator_iff (shell_measurable _ _)).mpr hg
  refine ⟨(h₁.add h₂).congr he.symm, ?_⟩
  rw [eLpNorm_congr_ae he]
  exact (eLpNorm_add_le h₁ h₂ hp).trans_eq (by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball,
      eLpNorm_indicator_eq_eLpNorm_restrict (shell_measurable _ _)])

variable [NormedSpace ℝ E]

namespace Cutoff

variable (χ : Cutoff d)

theorem extend_add (c : Domain d) (R : ℝ) (f g : Domain d → E) :
    χ.extend c R (f + g) = χ.extend c R f + χ.extend c R g := by
  funext x
  by_cases hx : ‖x-c‖ ≤ R
  · simp [extend, hx]
  simp only [extend, if_neg hx, outside, Pi.add_apply, smul_add, smul_sub]
  abel

theorem extend_sub (c : Domain d) (R : ℝ) (f g : Domain d → E) :
    χ.extend c R (f - g) = χ.extend c R f - χ.extend c R g := by
  funext x
  by_cases hx : ‖x-c‖ ≤ R
  · simp [extend, hx]
  simp only [extend, if_neg hx, outside, Pi.sub_apply, smul_sub]
  abel

theorem extend_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (c : Domain d) (R : ℝ) (r : 𝕜) (f : Domain d → E) :
    χ.extend c R (r • f) = r • χ.extend c R f := by
  funext x
  by_cases hx : ‖x-c‖ ≤ R
  · simp [extend, hx]
  simp only [extend, if_neg hx, outside, Pi.smul_apply, smul_sub, smul_comm _ r]

theorem extend_shell (c : Domain d) (R : ℝ) (f : Domain d → E) :
    EqOn (χ.extend c R f) (χ.outside c R f) (shell c R) :=
  fun _ hx => if_neg hx.1.not_ge

variable [NeZero d]

theorem extend_congr (hR : 0 < R) (h : f =ᵐ[volume.restrict (ball c R)] g) :
    χ.extend c R f =ᵐ[volume] χ.extend c R g := by
  have h₁ := (P_quasiMeasurePreserving hR le_rfl (by norm_num : (1:ℝ) ≤ 2)).ae_eq_comp h
  have h₂ := (P_quasiMeasurePreserving hR (by norm_num : (1:ℝ) ≤ 2) le_rfl).ae_eq_comp h
  have he (v : Domain d → E) := glued_ae hR
    ((χ.agrees c R v).mono ball_subset_closedBall) (χ.extend_shell c R v)
    (fun _ hx => (χ.extend_zero hR v hx).eq_of_nhds)
  refine (he f).trans (EventuallyEq.trans ?_ (he g).symm)
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mp h,
    (ae_restrict_iff' (shell_measurable c R)).mp h₁,
    (ae_restrict_iff' (shell_measurable c R)).mp h₂] with x hx h1 h2
  simp only [Pi.add_apply]
  congr 1
  · by_cases hm : x ∈ ball c R
    · simp [hm, hx hm]
    · simp [hm]
  · by_cases hm : x ∈ shell c R
    · simp only [Function.comp_apply] at h1 h2
      simp [hm, outside, h1 hm, h2 hm]
    · simp [hm]

theorem outside_bound (hR : 0 < R) (hp : 1 ≤ p) (hpt : p < ⊤)
    (hf : AEStronglyMeasurable f (volume.restrict (ball c R))) :
    AEStronglyMeasurable (χ.outside c R f) (volume.restrict (shell c R)) ∧
    eLpNorm (χ.outside c R f) p (volume.restrict (shell c R)) ≤
      5 * ENNReal.ofReal (distortion d p) * eLpNorm f p (volume.restrict (ball c R)) := by
  obtain ⟨h₁, hb₁⟩ := P_pullback hR le_rfl (by norm_num : (1:ℝ) ≤ 2) hp hpt hf
  obtain ⟨h₂, hb₂⟩ := P_pullback hR (by norm_num : (1:ℝ) ≤ 2) le_rfl hp hpt hf
  have h₁' := h₁.const_smul (3:ℝ)
  have h₂' := h₂.const_smul (2:ℝ)
  refine ⟨(χ.scaled_smooth c R).continuous.aestronglyMeasurable.smul (h₁'.sub h₂'), ?_⟩
  refine le_trans (eLpNorm_mono ?_) ((eLpNorm_sub_le h₁' h₂' hp).trans ?_)
  · intro x
    rw [outside, norm_smul, Real.norm_of_nonneg (χ.scaled_range c R x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.scaled_range c R x).2
  rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 3),
    Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  exact (add_le_add (mul_le_mul_right hb₁ _) (mul_le_mul_right hb₂ _)).trans_eq (by ring)

theorem extend_bound (hR : 0 < R) (hp : 1 ≤ p) (hpt : p < ⊤)
    (hf : AEStronglyMeasurable f (volume.restrict (ball c R))) :
    AEStronglyMeasurable (χ.extend c R f) volume ∧ eLpNorm (χ.extend c R f) p volume ≤
      ENNReal.ofReal (M₀ d p) * eLpNorm f p (volume.restrict (ball c R)) := by
  obtain ⟨ho, hb⟩ := χ.outside_bound hR hp hpt hf
  obtain ⟨hm, he⟩ := glued_norm hR hp ((χ.agrees c R f).mono ball_subset_closedBall)
    (χ.extend_shell c R f) (fun _ hx => (χ.extend_zero hR f hx).eq_of_nhds) hf ho
  refine ⟨hm, he.trans ((add_le_add le_rfl hb).trans_eq ?_)⟩
  have := distortion_pos d p
  rw [M₀, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5), ENNReal.ofReal_ofNat, add_mul, one_mul]

theorem memLp (hR : 0 < R) (hp : 1 ≤ p) (hpt : p < ⊤)
    (hf : MemLp f p (volume.restrict (ball c R))) : MemLp (χ.extend c R f) p volume := by
  obtain ⟨hm, he⟩ := χ.extend_bound hR hp hpt hf.1
  exact ⟨hm, he.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩

section Operator

variable (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] [Fact (1 ≤ p)]
    (c : Domain d) (hR : 0 < R) (hpt : p < ⊤)

/-- The formula descends to a linear operator on Lᵖ classes. The scalar
can in particular be real or complex. -/
def linear : Lp E p (volume.restrict (ball c R)) →ₗ[𝕜] Lp E p (volume : Measure (Domain d)) where
  toFun f := (χ.memLp hR (Fact.out : 1 ≤ p) hpt (Lp.memLp f)).toLp _
  map_add' f g := by
    let B (f : Lp E p (volume.restrict (ball c R))) :=
      χ.memLp hR (Fact.out : 1 ≤ p) hpt (Lp.memLp f)
    apply Lp.ext
    apply (B (f+g)).coeFn_toLp.trans
    apply (χ.extend_congr hR (Lp.coeFn_add f g)).trans
    rw [χ.extend_add]
    exact (((B f).coeFn_toLp.add (B g).coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm)
  map_smul' r f := by
    let B (f : Lp E p (volume.restrict (ball c R))) :=
      χ.memLp hR (Fact.out : 1 ≤ p) hpt (Lp.memLp f)
    apply Lp.ext
    apply (B (r • f)).coeFn_toLp.trans
    apply (χ.extend_congr hR (Lp.coeFn_smul r f)).trans
    rw [χ.extend_smul, RingHom.id_apply]
    apply EventuallyEq.trans _ (Lp.coeFn_smul _ _).symm
    filter_upwards [(B f).coeFn_toLp] with x hx
    exact congrArg (r • ·) hx.symm

theorem linear_bound (f : Lp E p (volume.restrict (ball c R))) :
    ‖χ.linear 𝕜 c hR hpt f‖ ≤ M₀ d p * ‖f‖ := by
  have he := (χ.extend_bound hR (Fact.out : 1 ≤ p) hpt (Lp.memLp f).1).2
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (M₀_pos d p).le (norm_nonneg _)),
    ENNReal.ofReal_mul (M₀_pos d p).le, ofReal_norm, ofReal_norm, Lp.enorm_def f]
  change ‖(χ.memLp hR (Fact.out : 1 ≤ p) hpt (Lp.memLp f)).toLp _‖ₑ ≤ _
  rw [Lp.enorm_toLp]
  exact he

def operator :
    Lp E p (volume.restrict (ball c R)) →L[𝕜] Lp E p (volume : Measure (Domain d)) :=
  (χ.linear 𝕜 c hR hpt).mkContinuous (M₀ d p) (χ.linear_bound 𝕜 c hR hpt)

theorem operator_ae (f : Lp E p (volume.restrict (ball c R))) :
    ⇑(χ.operator 𝕜 c hR hpt f) =ᵐ[volume] χ.extend c R f :=
  (χ.memLp hR (Fact.out : 1 ≤ p) hpt (Lp.memLp f)).coeFn_toLp

theorem operator_restrict (f : Lp E p (volume.restrict (ball c R))) :
    ⇑(χ.operator 𝕜 c hR hpt f) =ᵐ[volume.restrict (ball c R)] ⇑f := by
  filter_upwards [ae_restrict_of_ae (χ.operator_ae 𝕜 c hR hpt f),
    ae_restrict_mem measurableSet_ball] with x he hx
  exact he.trans (χ.agrees c R f (ball_subset_closedBall hx))

theorem operator_bound (f : Lp E p (volume.restrict (ball c R))) :
    ‖χ.operator 𝕜 c hR hpt f‖ ≤ M₀ d p * ‖f‖ :=
  χ.linear_bound 𝕜 c hR hpt f

end Operator
end Cutoff
end Curvature.Extension.Ball.Density
