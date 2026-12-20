import Curvature.Extension.Classical.Interior.Basic
import Curvature.Extension.Radial.RightInverse.Translate

/-!
# Smooth translations of compactly supported fields into weighted L²

Near parameter zero the translates have one common compact support.
Multiplication by the given continuous weight on that compact set
is bounded from the uniform norm to L². This gives parameter derivatives
of every order without evaluating any L² equivalence class at a point.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology BoundedContinuousFunction

noncomputable section

namespace Curvature.Extension.Classical.Interior

open Radial.Translate

variable {E : Type*} [NormedAddCommGroup E]

theorem memLp_compact {S : Set X} (hS : IsCompact S) {f : X → E}
    (hf : Continuous f) {p : ℝ≥0∞} : MemLp f p (volume.restrict S) := by
  letI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  obtain ⟨C,h⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem hS.measurableSet).mono fun x hx => h x hx)

variable [NormedSpace ℝ E] {w : X → ℝ} {μ : Measure X}

private theorem weighted_bcf_mem (hw : MemLp w 2 μ) (b : X →ᵇ E) :
    MemLp (fun x => w x • b x) 2 μ := by
  refine hw.of_le_mul (c := ‖b‖) (hw.1.smul b.continuous.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (b.norm_coe_le_norm x) (norm_nonneg _)

def weightedBCF (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (hw : MemLp w 2 μ) :
    (X →ᵇ E) →L[ℝ] Lp E 2 μ := by
  let L : (X →ᵇ E) →ₗ[ℝ] Lp E 2 μ :=
    { toFun := fun b => (weighted_bcf_mem hw b).toLp _
      map_add' := by
        intro a b
        rw [← MemLp.toLp_add]
        apply Lp.ext
        filter_upwards [(weighted_bcf_mem hw (a+b)).coeFn_toLp,
          ((weighted_bcf_mem hw a).add (weighted_bcf_mem hw b)).coeFn_toLp] with x hx h
        rw [hx,h,BoundedContinuousFunction.add_apply,smul_add,Pi.add_apply]
      map_smul' := by
        intro c b
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply Lp.ext
        filter_upwards [(weighted_bcf_mem hw (c • b)).coeFn_toLp,
          ((weighted_bcf_mem hw b).const_smul c).coeFn_toLp] with x hx h
        rw [hx,h,BoundedContinuousFunction.smul_apply,smul_comm,Pi.smul_apply] }
  refine L.mkContinuous ‖hw.toLp _‖ fun b => ?_
  rw [mul_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  change ∀ᵐ x ∂μ, ‖(weighted_bcf_mem hw b).toLp _ x‖ ≤ ‖b‖ * ‖hw.toLp _ x‖
  filter_upwards [(weighted_bcf_mem hw b).coeFn_toLp, hw.coeFn_toLp] with x hx h
  rw [hx,h,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right (b.norm_coe_le_norm x) (norm_nonneg _)

theorem weightedBCF_ae (hw : MemLp w 2 μ) (b : X →ᵇ E) :
    ⇑(weightedBCF E hw b) =ᵐ[μ] fun x => w x • b x :=
  (weighted_bcf_mem hw b).coeFn_toLp

variable {f : X → E}

theorem compact_jets (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    Calculus.BoundedJets f univ := by
  choose C hC using fun n => (hk.iteratedFDeriv (𝕜 := ℝ) n).exists_bound_of_continuous
    (hf.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl _))
  exact ⟨C, fun n x _ => hC n x⟩

theorem shift_L2 (hμ : μ = volume) {Φ : X → Lp E 2 μ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hw : Continuous w) (hΦ : ∀ h, ⇑(Φ h) =ᵐ[μ] fun x => w x • f (x+h)) :
    ContDiffAt ℝ ∞ Φ 0 ∧
      ∀ {m : ℕ} (σ : Fin m → X), ⇑(jet σ Φ 0) =ᵐ[μ] fun x => w x • jet σ f x := by
  subst μ
  obtain ⟨R,_,hR⟩ := hk.isCompact.isBounded.exists_pos_norm_lt
  let S := closedBall (0 : X) (R+1)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hw' : MemLp (S.indicator w) 2 volume :=
    (memLp_indicator_iff_restrict hS.measurableSet).mpr (memLp_compact hS hw)
  let L := weightedBCF E hw'
  have hb := compact_jets hf hk
  have he : Φ =ᶠ[𝓝 0] L ∘ shift hf hb := by
    filter_upwards [ball_mem_nhds (0 : X) zero_lt_one] with h hh
    apply Lp.ext
    filter_upwards [hΦ h, weightedBCF_ae hw' (shift hf hb h)] with x hx h'
    change Φ h x = weightedBCF E hw' (shift hf hb h) x
    rw [hx,h',shift_apply]
    by_cases hxs : x ∈ S
    · rw [indicator_of_mem hxs]
    have hz : f (x+h) = 0 := by
      by_contra hn
      have hh' := mem_ball_zero_iff.mp hh
      have hxt := norm_sub_le (x+h) h
      rw [add_sub_cancel_right] at hxt
      exact hxs (mem_closedBall_zero_iff.mpr (by linarith [hR _ (subset_tsupport _ hn)]))
    rw [hz,smul_zero,smul_zero]
  refine ⟨((L.contDiff.comp (shift_smooth hf hb)).contDiffAt).congr_of_eventuallyEq he,
    fun {m} σ => ?_⟩
  rw [jet, (he.iteratedFDeriv ℝ m).eq_of_nhds,
    L.iteratedFDeriv_comp_left (shift_smooth hf hb).contDiffAt
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)]
  refine (weightedBCF_ae hw' _).trans (.of_forall fun x => ?_)
  change S.indicator w x • (iteratedFDeriv ℝ m (shift hf hb) 0 σ) x = w x • jet σ f x
  rw [shift_iterated,add_zero]
  by_cases hxs : x ∈ S
  · rw [indicator_of_mem hxs]
    rfl
  have hz : iteratedFDeriv ℝ m f x = 0 := by
    by_contra hn
    have hh := hR _ (tsupport_iteratedFDeriv_subset m (subset_tsupport _ hn))
    exact hxs (mem_closedBall_zero_iff.mpr (by linarith))
  simp [jet,hz]

end Curvature.Extension.Classical.Interior
