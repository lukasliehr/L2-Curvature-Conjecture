import Curvature.ProductSlab.Completed.InteriorLimit
import Curvature.ProductSlab.Completed.LevelLebesgue

/-!
# Restriction of functions to the levels in `L²_loc`

For `st:fd160-1:face-limit`, step 2. The trace estimate for `|χf|²` with a cutoff χ in the open
strip bounds the `L²` norm of f on a compact part of a level by the `L²(dt dx)` norms of f and
`∂_tf` on a larger interior cylinder. The constant does not depend on the phase, the level and f.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal ComplexConjugate
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalizedPhase.Interval
open Wave (Point dx)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} {D : Data S} {W : Window S}

/-- A compact subset of an open strip lies in an interior cylinder. -/
theorem compact_cylinder {a b : ℝ} {K : Set (ℝ × Space)} (hK : IsCompact K)
    (h : K ⊆ openStrip a b) : ∃ c d R, a < c ∧ d < b ∧ K ⊆ Icc c d ×ˢ ball 0 R := by
  rcases K.eq_empty_or_nonempty with rfl | hn
  · exact ⟨a + 1,b - 1,0,lt_add_one a,sub_one_lt b,empty_subset _⟩
  obtain ⟨p,hp,hp'⟩ := hK.exists_isMinOn hn continuous_fst.continuousOn
  obtain ⟨q,hq,hq'⟩ := hK.exists_isMaxOn hn continuous_fst.continuousOn
  obtain ⟨R,hR⟩ := hK.isBounded.subset_ball (0 : ℝ × Space)
  refine ⟨p.1,q.1,R,(h hp).1.1,(h hq).1.2,fun z hz => ⟨⟨hp' hz,hq' hz⟩,?_⟩⟩
  exact mem_ball_zero_iff.mpr ((norm_snd_le z).trans_lt (mem_ball_zero_iff.mp (hR hz)))

namespace Face

variable (H : Face D W)

theorem levels_finite {K : Set (W.J × Space)} (hK : IsCompact K) (s : ℝ) :
    H.levels s K < ⊤ := by
  have hc : IsClosed {q | D.w W H.σ H.θ q = s} :=
    isClosed_eq (D.w_continuous H.σ H.θ W) continuous_const
  have h : H.levels s K = H.null.nuL s (Subtype.val ⁻¹' K) :=
    Measure.map_apply measurable_subtype_coe hK.isClosed.measurableSet
  rw [h]
  exact (H.null.compact_finite s _ (hc.isClosedEmbedding_subtypeVal.isCompact_preimage hK)).2

theorem levels_integrable {E : Type*} [NormedAddCommGroup E] {F : W.J × Space → E}
    (hF : Continuous F) (hk : HasCompactSupport F) (s : ℝ) : Integrable F (H.levels s) := by
  have hc : IsClosed {q | D.w W H.σ H.θ q = s} :=
    isClosed_eq (D.w_continuous H.σ H.θ W) continuous_const
  refine ((MeasurableEmbedding.subtype_coe hc.measurableSet).integrable_map_iff).mpr ?_
  exact (H.null.level_integrable hF hk s).2

/-- The trace estimate in `L²` for functions with compact support in the open strip. -/
theorem levels_square {v : ℝ × Space → ℂ} (hv : ContDiff ℝ 1 v) (hk : HasCompactSupport v)
    (ht : tsupport v ⊆ openStrip W.a W.b) {B : ℝ}
    (hB : ∀ q : W.J × Space, incl q ∈ tsupport v → D.density W q ≤ B) (s : ℝ) :
    eLpNorm (fun q => v (incl q)) 2 (H.levels s) ^ 2 ≤ ENNReal.ofReal B * (eLpNorm v 2 volume +
      eLpNorm (fun z => fderiv ℝ v z (direction (d := 3) 0)) 2 volume) ^ 2 := by
  let e := direction (d := 3) 0
  let P (z : ℝ × Space) := fderiv ℝ v z e
  let G (z : ℝ × Space) := v z * conj (v z)
  have hc : ContDiff ℝ 1 fun z => conj (v z) := Complex.conjCLE.contDiff.comp hv
  have hG : ContDiff ℝ 1 G := hv.mul hc
  have hz {z : ℝ × Space} (h : z ∉ tsupport v) : G z = 0 := by
    change v z * _ = 0
    rw [image_eq_zero_of_notMem_tsupport h,zero_mul]
  have hGk : HasCompactSupport G := HasCompactSupport.intro hk.isCompact fun z => hz
  have hGt : tsupport G ⊆ openStrip W.a W.b :=
    (tsupport_le (isClosed_tsupport v) fun z => hz).trans ht
  have hP : Continuous P := (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hPk : HasCompactSupport P := hk.fderiv_apply (𝕜 := ℝ) e
  have hd (z) : ‖fderiv ℝ G z e‖ ≤ 2 * (‖v z‖ * ‖P z‖) := by
    have h₁ := (hv.differentiable one_ne_zero) z
    have h₂ : HasFDerivAt (fun z => conj (v z)) (Complex.conjCLE.toContinuousLinearMap.comp
      (fderiv ℝ v z)) z := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z h₁.hasFDerivAt
    have h₃ : fderiv ℝ G z e = v z * conj (P z) + conj (v z) * P z := by
      rw [show fderiv ℝ G z = _ from (h₁.hasFDerivAt.mul h₂).fderiv]
      rfl
    rw [h₃]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul,norm_mul,RCLike.norm_conj,RCLike.norm_conj]
    ring
  let m (q : W.J × Space) : ℝ := (D.density W q)⁻¹ * ‖v (incl q)‖ ^ 2
  have hvi : Continuous fun q : W.J × Space => v (incl q) := hv.continuous.comp incl_continuous
  have hvk : HasCompactSupport fun q : W.J × Space => v (incl q) := incl_compact hk
  have hm : Continuous m :=
    ((D.density_continuous W).inv₀ fun q => (D.density_pos W q).ne').mul (hvi.norm.pow 2)
  have hmk : HasCompactSupport m := HasCompactSupport.intro hvk.isCompact fun q hq => by
    have h : v (incl q) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun q : W.J × Space => v (incl q)) hq
    change _ * ‖v (incl q)‖ ^ 2 = 0
    rw [h,norm_zero,zero_pow two_ne_zero,mul_zero]
  have hm₀ (q) : 0 ≤ m q := mul_nonneg (inv_nonneg.mpr (D.density_pos W q).le) (sq_nonneg _)
  have hvP : Continuous fun z => 2 * (‖v z‖ * ‖P z‖) :=
    continuous_const.mul (hv.continuous.norm.mul hP.norm)
  have hi : Integrable fun z => 2 * (‖v z‖ * ‖P z‖) :=
    hvP.integrable_of_hasCompactSupport (HasCompactSupport.intro hk.isCompact fun z h => by
      rw [image_eq_zero_of_notMem_tsupport h,norm_zero,zero_mul,mul_zero])
  have h₁ : ∫ q, m q ∂H.levels s ≤ ∫ z, 2 * (‖v z‖ * ‖P z‖) := by
    have h := H.levels_trace hG hGk hGt s
    have he : ∫ q, (D.density W q)⁻¹ • G (incl q) ∂H.levels s =
        ((∫ q, m q ∂H.levels s : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (.of_forall fun q => ?_)
      change _ • (v (incl q) * conj (v (incl q))) = (((D.density W q)⁻¹ * ‖v (incl q)‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.mul_conj',Complex.real_smul]
      push_cast
      ring
    rw [he,Complex.norm_real] at h
    exact (le_abs_self _).trans (h.trans (integral_mono_of_nonneg
      (.of_forall fun z => norm_nonneg _) hi (.of_forall hd)))
  have h₂ : ENNReal.ofReal (∫ z, 2 * (‖v z‖ * ‖P z‖)) ≤
      (eLpNorm v 2 volume + eLpNorm P 2 volume) ^ 2 := by
    have hvm : Measurable fun z => ‖v z‖ₑ * ‖P z‖ₑ :=
      hv.continuous.enorm.measurable.mul hP.enorm.measurable
    have he : ENNReal.ofReal (∫ z, 2 * (‖v z‖ * ‖P z‖)) = 2 * ∫⁻ z, ‖v z‖ₑ * ‖P z‖ₑ := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun z =>
        mul_nonneg zero_le_two (mul_nonneg (norm_nonneg _) (norm_nonneg _))),
        ← lintegral_const_mul _ hvm]
      refine lintegral_congr fun z => ?_
      rw [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm,ofReal_norm,
        ENNReal.ofReal_ofNat]
    have h : ∫⁻ z, ‖v z‖ₑ * ‖P z‖ₑ ≤ eLpNorm v 2 volume * eLpNorm P 2 volume := by
      have h := Background.cauchy_schwarz (μ := volume) hv.continuous.norm.aestronglyMeasurable
        hP.norm.aestronglyMeasurable
      simpa only [enorm_norm,eLpNorm_norm] using h
    rw [he]
    calc 2 * ∫⁻ z, ‖v z‖ₑ * ‖P z‖ₑ ≤ 2 * (eLpNorm v 2 volume * eLpNorm P 2 volume) :=
          mul_le_mul_right h 2
      _ ≤ 2 * (eLpNorm v 2 volume * eLpNorm P 2 volume) +
          (eLpNorm v 2 volume ^ 2 + eLpNorm P 2 volume ^ 2) := le_self_add
      _ = _ := by ring
  have h₃ : eLpNorm (fun q => v (incl q)) 2 (H.levels s) ^ 2 ≤
      ENNReal.ofReal B * ENNReal.ofReal (∫ q, m q ∂H.levels s) := by
    rw [TransportCap.square_norm,ofReal_integral_eq_lintegral_ofReal (H.levels_integrable hm hmk s)
      (.of_forall hm₀),← lintegral_const_mul _ hm.measurable.ennreal_ofReal]
    refine lintegral_mono fun q => ?_
    by_cases hq : incl q ∈ tsupport v
    · have hρ := D.density_pos W q
      have hb := hB q hq
      rw [← ENNReal.ofReal_mul (hρ.le.trans hb),← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      change _ ≤ B * ((D.density W q)⁻¹ * ‖v (incl q)‖ ^ 2)
      rw [← mul_assoc,← div_eq_mul_inv]
      exact le_mul_of_one_le_left (sq_nonneg _) ((one_le_div hρ).mpr hb)
    · rw [image_eq_zero_of_notMem_tsupport hq,enorm_zero,zero_pow two_ne_zero]
      exact zero_le
  exact h₃.trans (mul_le_mul_right ((ENNReal.ofReal_le_ofReal h₁).trans h₂) _)

end Face

/-- The restrictions of smooth functions to the compact parts of all levels are bounded in `L²` by
the function and its time derivative on an interior cylinder. -/
theorem Data.trace_bound (D : Data S) (W : Window S) {c d : ℝ} (R : ℝ) (hc : W.a < c)
    (hd : d < W.b) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ c' d' R' : ℝ, W.a < c' ∧ d' < W.b ∧
      ∀ (H : Face D W) (s : ℝ) (f : ℝ × Space → ℂ), ContDiffOn ℝ ∞ f (openStrip W.a W.b) →
        eLpNorm (fun q : W.J × Space => f (incl q)) 2
          ((H.levels s).restrict (incl ⁻¹' (Icc c d ×ˢ ball 0 R))) ≤
            C * (eLpNorm f 2 (volume.restrict (Icc c' d' ×ˢ ball 0 R')) +
              eLpNorm (fun z => fderiv ℝ f z (direction (d := 3) 0)) 2
                (volume.restrict (Icc c' d' ×ˢ ball 0 R'))) := by
  let e := direction (d := 3) 0
  have ho := (openStrip W.a W.b).isOpen
  have hK : IsCompact (Icc c d ×ˢ closedBall (0 : Space) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKo : Icc c d ×ˢ closedBall (0 : Space) R ⊆ openStrip W.a W.b :=
    prod_mono (fun t ht => ⟨hc.trans_le ht.1,ht.2.trans_lt hd⟩) (subset_univ _)
  obtain ⟨χ,hχ,hχ₁,hχk,hχt,⟨V,-,hV,hχV⟩,-⟩ := euclidean_cutoff hK ho hKo
  obtain ⟨c',d',R',hc',hd',hs⟩ := compact_cylinder hχk.isCompact hχt
  set Q := Icc c' d' ×ˢ ball (0 : Space) R' with hQ
  have hQm : MeasurableSet Q := cylinder_measurable c' d' R'
  have hQo : Q ⊆ openStrip W.a W.b :=
    prod_mono (fun t ht => ⟨hc'.trans_le ht.1,ht.2.trans_lt hd'⟩) (subset_univ _)
  have hdχ : Continuous fun z => fderiv ℝ χ z e :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨a,ha⟩ := hdχ.bounded_above_of_compact_support (hχk.fderiv_apply (𝕜 := ℝ) e)
  obtain ⟨B,hB⟩ := (incl_closed.isCompact_preimage hχk.isCompact).exists_bound_of_continuousOn
    (D.density_continuous W).continuousOn
  refine ⟨ENNReal.ofReal √(max B 0) * (1 + ENNReal.ofReal a),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by finiteness),c',d',R',hc',hd',fun H s f hf => ?_⟩
  have hf₁ : ContDiffOn ℝ 1 f (openStrip W.a W.b) := hf.of_le (by simp)
  let v (z : ℝ × Space) := χ z • f z
  have hv : ContDiff ℝ 1 v := cut_contDiff ho (hχ.of_le (by simp)) hχt hf₁
  have hv₀ {z : ℝ × Space} (h : z ∉ tsupport χ) : v z = 0 := by
    change χ z • f z = 0
    rw [image_eq_zero_of_notMem_tsupport h,zero_smul]
  have hvt : tsupport v ⊆ tsupport χ := tsupport_le (isClosed_tsupport χ) fun z => hv₀
  have hvk : HasCompactSupport v := HasCompactSupport.intro hχk.isCompact fun z => hv₀
  have hvd {z : ℝ × Space} (hz : z ∈ openStrip W.a W.b) :
      fderiv ℝ v z e = fderiv ℝ χ z e • f z + χ z • fderiv ℝ f z e := by
    rw [show fderiv ℝ v z = _ from
      fderiv_fun_smul ((hχ.differentiable (by simp)) z) (Face.open_differentiable hf₁ hz)]
    exact add_comm _ _
  have h₁ : eLpNorm (fun q : W.J × Space => f (incl q)) 2
      ((H.levels s).restrict (incl ⁻¹' (Icc c d ×ˢ ball 0 R))) ≤
        eLpNorm (fun q => v (incl q)) 2 (H.levels s) := by
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem ((cylinder_measurable c d R).preimage
      incl_continuous.measurable)] with q hq
    change _ = χ (incl q) • f (incl q)
    rw [hχV _ (hV ⟨hq.1,ball_subset_closedBall hq.2⟩),one_smul]
  have h₂ := H.levels_square hv hvk (hvt.trans hχt) (B := max B 0)
    (fun q hq => (le_abs_self _).trans ((hB q (hvt hq)).trans (le_max_left _ _))) s
  set x := eLpNorm f 2 (volume.restrict Q)
  set y := eLpNorm (fun z => fderiv ℝ f z e) 2 (volume.restrict Q)
  have h₃ : eLpNorm v 2 volume ≤ x := by
    change _ ≤ eLpNorm f 2 (volume.restrict Q)
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hQm]
    refine eLpNorm_mono fun z => ?_
    by_cases hz : z ∈ Q
    · rw [indicator_of_mem hz]
      change ‖χ z • f z‖ ≤ _
      rw [norm_smul,Real.norm_of_nonneg (hχ₁ z).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ₁ z).2
    · rw [hv₀ fun h => hz (hs h),norm_zero]
      exact norm_nonneg _
  have hvt' : tsupport (fun z => fderiv ℝ v z e) ⊆ Q :=
    (tsupport_fderiv_apply_subset ℝ e).trans (hvt.trans hs)
  have h₄ : eLpNorm (fun z => fderiv ℝ v z e) 2 volume ≤ ENNReal.ofReal a * x + y := by
    have hz : eLpNorm (fun z => fderiv ℝ v z e) 2 volume = eLpNorm (fun z =>
        fderiv ℝ χ z e • f z + χ z • fderiv ℝ f z e) 2 (volume.restrict Q) := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hQm]
      congr 1
      funext z
      by_cases hz : z ∈ Q
      · rw [indicator_of_mem hz,hvd (hQo hz)]
      · rw [indicator_of_notMem hz]
        exact image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ v z e) fun h => hz (hvt' h)
    have m₁ : AEStronglyMeasurable f (volume.restrict Q) :=
      (hf.continuousOn.mono hQo).aestronglyMeasurable hQm
    have m₂ : AEStronglyMeasurable (fun z => fderiv ℝ f z e) (volume.restrict Q) :=
      ((Face.open_deriv hf₁ e).mono hQo).aestronglyMeasurable hQm
    rw [hz]
    refine (eLpNorm_add_le (hdχ.aestronglyMeasurable.smul m₁)
      (hχ.continuous.aestronglyMeasurable.smul m₂) one_le_two).trans (add_le_add ?_ ?_)
    · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun z => ?_) 2
      rw [Pi.smul_apply',norm_smul]
      exact mul_le_mul_of_nonneg_right (ha z) (norm_nonneg _)
    · refine eLpNorm_mono fun z => ?_
      rw [Pi.smul_apply',norm_smul,Real.norm_of_nonneg (hχ₁ z).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ₁ z).2
  have h₅ : eLpNorm (fun q => v (incl q)) 2 (H.levels s) ≤ ENNReal.ofReal √(max B 0) *
      (eLpNorm v 2 volume + eLpNorm (fun z => fderiv ℝ v z e) 2 volume) := by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp (h₂.trans_eq ?_)
    rw [mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (le_max_right _ _)]
  refine h₁.trans (h₅.trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_right ((add_le_add h₃ h₄).trans ?_) _
  calc x + (ENNReal.ofReal a * x + y) = (1 + ENNReal.ofReal a) * x + 1 * y := by ring
    _ ≤ (1 + ENNReal.ofReal a) * x + (1 + ENNReal.ofReal a) * y :=
      add_le_add_right (mul_le_mul_left le_self_add _) _
    _ = _ := by ring

end Curvature.ProductSlab
