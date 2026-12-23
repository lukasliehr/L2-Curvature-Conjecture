import Curvature.ProductSlab.FaceTraces

/-!
# Screen bound for the normal derivative

Lemma `st:fd156-1:screen`. The screen of `Tφ` is commuted to the generator derivative and the
screens of the frame components `e_i φ`, which belong to Y. The commutation errors are products
of coefficients with first derivatives, bounded on the face by the fourth norms of
`Curvature.ProductSlab.FaceTraces`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (arraySq Test)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} {D : Data S} {W : Window S} {b K : ℝ} {f : W.J × Space → ℝ}

/-- The pointwise commutation on a face. -/
theorem Face.screen_normal (H : Face D W) (hf : SmoothScalar A f) (q : W.J × Space) :
    H.screen ((D.setting W).T f) q ≤ H.rayArray f q + H.screenArray f q +
      lapseLen (D.setting W) q * timeLen (D.setting W) f q +
        (3 * spatialLen (D.setting W) q + temporalLen (D.setting W) q) *
          gradLen (D.setting W) f q := screen_phase (D.setting W) hf H.null q

namespace Data

/-- The fourth norms of the first derivatives of a test on a face. -/
theorem _root_.Curvature.ProductSlab.Face.derivative_four (H : Face D W) (hD : D.Sections W K)
    (hn : ∀ q, D.n W q ≤ 1) (hS : D.Sobolev W K) (hf : Test A f) (hY : D.Y W f ≠ ⊤) :
    H.norm 4 (gradLen (D.setting W) f) ≤ ENNReal.ofReal (7/4) * (ENNReal.ofReal K * D.Y W f) ∧
      H.norm 4 (timeLen (D.setting W) f) ≤ ENNReal.ofReal K * D.Y W f := by
  have hKY : ENNReal.ofReal K * D.Y W f ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hY
  have hd (i : Fin 3) := smooth_d (D.setting W) hf.smooth i
  have hr {h : W.J × Space → ℝ} (hh : SmoothScalar A h)
      (h₆ : ∀ t, D.norm W 6 h t ≤ ENNReal.ofReal K * D.Y W f)
      (h₂ : ∀ t, D.norm W 2 (gradLen (D.setting W) h) t ≤ D.Y W f) :
      H.norm 4 h ≤ ENNReal.ofReal K * D.Y W f := by
    refine (ENNReal.pow_le_pow_left_iff (n := 4) (by norm_num)).mp
      ((H.four_le hD hn hh hKY hY h₆ h₂).trans_eq ?_)
    ring
  constructor
  · refine H.array_four (u := fun i q => (D.setting W).d f q i)
      (fun i => scalar_continuous (hd i)) Finset.univ (fun i _ => hr (hd i) (fun t => ?_)
        fun t => ?_) (fun i hi => absurd (Finset.mem_univ i) hi) (by norm_num) ?_
    · refine (eLpNorm_mono_real fun x => ?_).trans (le_self_add.trans (six_le_Y hS hf t))
      exact abs_le_length ((D.setting W).d f (t,x)) i
    · refine (eLpNorm_mono_real fun x => ?_).trans (le_self_add.trans (slices_le_Y f t))
      rw [Real.norm_of_nonneg (gradLen_nonneg _ _ _)]
      refine Real.sqrt_le_sqrt ?_
      exact Finset.single_le_sum (f := fun j =>
        arraySq ((D.setting W).d (fun q => (D.setting W).d f q j) (t,x)))
        (fun _ _ => arraySq_nonneg _) (Finset.mem_univ i)
    · rw [Finset.card_univ,Fintype.card_fin]
      norm_num
  · refine (eLpNorm_norm (μ := H.measure) ((D.setting W).T f)).trans_le
      (hr (smooth_T _ hf.smooth) (fun t => ?_) fun t => ?_)
    · rw [← Framed.normal_norm]
      exact le_add_self.trans (six_le_Y hS hf t)
    · exact le_add_self.trans (slices_le_Y f t)

/-- **Lemma** `st:fd156-1:screen`. -/
theorem screen_bound (hD : D.Sections W K) (hS : D.Sobolev W K) (hc : D.Coefficients W b)
    (hn : ∀ q, D.n W q ≤ 1) (hK : 1 ≤ K) (hf : Test A f) :
    (⨆ H : Face D W, H.norm 2 (H.screen ((D.setting W).T f))) ≤
        D.Y W f + ENNReal.ofReal (30 * K ^ 2 * b) * D.Y W f ∧
      (b ≤ 1/8 → D.Y W f + ENNReal.ofReal (30 * K ^ 2 * b) * D.Y W f ≤
        ENNReal.ofReal (6 * K ^ 2) * D.Y W f) := by
  have hb := hc.nonneg
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  constructor
  · refine iSup_le fun H => ?_
    rcases eq_or_ne (D.Y W f) ⊤ with hY | hY
    · rw [hY,top_add]
      exact le_top
    obtain ⟨h₁,h₂⟩ := H.derivative_four hD hn hS hf hY
    have h₃ := H.spatial_four hD hn hK hc
    have h₄ := H.temporal_four hD hn hK hc
    have cA := spatialLen_continuous (D.setting W)
    have c₀ := temporalLen_continuous (D.setting W)
    have ca := lapseLen_continuous (D.setting W)
    have cg := gradLen_continuous (D.setting W) hf.smooth
    have cT := timeLen_continuous (D.setting W) hf.smooth
    have cs := H.screenArray_continuous hf.smooth
    have cr := H.rayArray_continuous hf.smooth
    have h24 : (2:ℝ≥0∞)⁻¹ = 4⁻¹ + 4⁻¹ := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
      norm_num [ENNReal.toReal_add]
    set y := D.Y W f with hy
    have e₁ : H.norm 2 (fun q => lapseLen (D.setting W) q * timeLen (D.setting W) f q) ≤
        ENNReal.ofReal (49/20 * K ^ 2 * b) * y := by
      refine (Background.holder h24 ca.aestronglyMeasurable cT.aestronglyMeasurable).trans ?_
      have h₅ : H.norm 4 (lapseLen (D.setting W)) ≤ H.norm 4 (temporalLen (D.setting W)) :=
        eLpNorm_mono_real fun q => by
          rw [Real.norm_of_nonneg (show 0 ≤ lapseLen (D.setting W) q from Real.sqrt_nonneg _)]
          exact lapse_length_le _ _
      refine (mul_le_mul' (h₅.trans h₄) h₂).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_pow hK₀]
      ring
    have e₂ : H.norm 2 (fun q => (3 * spatialLen (D.setting W) q + temporalLen (D.setting W) q) *
        gradLen (D.setting W) f q) ≤ ENNReal.ofReal (266/10 * K ^ 2 * b) * y := by
      refine (Background.holder h24 ((cA.const_mul 3).add c₀).aestronglyMeasurable
        cg.aestronglyMeasurable).trans ?_
      have h₅ : H.norm 4 (fun q => 3 * spatialLen (D.setting W) q + temporalLen (D.setting W) q) ≤
          3 * H.norm 4 (spatialLen (D.setting W)) + H.norm 4 (temporalLen (D.setting W)) := by
        refine (eLpNorm_add_le (cA.const_mul 3).aestronglyMeasurable c₀.aestronglyMeasurable
          (by norm_num)).trans (add_le_add_left (le_of_eq ?_) _)
        exact (eLpNorm_const_smul (3:ℝ) _ _ _).trans
          (congrArg (· * _) ((Real.enorm_of_nonneg (by norm_num)).trans (by norm_num)))
      refine (mul_le_mul' (h₅.trans (add_le_add (mul_le_mul_right h₃ _) h₄)) h₁).trans_eq ?_
      have h₆ : 3 * (ENNReal.ofReal (17/4) * (ENNReal.ofReal K * ENNReal.ofReal b)) +
          ENNReal.ofReal (49/20) * (ENNReal.ofReal K * ENNReal.ofReal b) =
          ENNReal.ofReal (152/10) * (ENNReal.ofReal K * ENNReal.ofReal b) := by
        rw [← mul_assoc,← add_mul,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      have h₇ : ENNReal.ofReal (266/10) = ENNReal.ofReal (152/10) * ENNReal.ofReal (7/4) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      rw [h₆,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num),h₇,
        ENNReal.ofReal_pow hK₀]
      ring
    have h₀ : H.norm 2 (fun q => H.rayArray f q + H.screenArray f q) ≤ y :=
      (eLpNorm_add_le cr.aestronglyMeasurable cs.aestronglyMeasurable one_le_two).trans
        ((add_comm _ _).trans_le (face_le_Y f H))
    refine (eLpNorm_mono_real fun q => ?_).trans ((eLpNorm_add_le ((cr.add cs).add
      (ca.mul cT)).aestronglyMeasurable (((cA.const_mul 3).add c₀).mul cg).aestronglyMeasurable
      one_le_two).trans ((add_le_add ((eLpNorm_add_le (cr.add cs).aestronglyMeasurable
        (ca.mul cT).aestronglyMeasurable one_le_two).trans (add_le_add h₀ e₁)) e₂).trans ?_))
    · rw [Real.norm_of_nonneg (H.screen_nonneg q _)]
      exact H.screen_normal hf.smooth q
    · rw [add_assoc,← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine add_le_add_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _
      nlinarith [mul_nonneg (sq_nonneg K) hb]
  · intro hb₁
    rw [← one_add_mul,← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    nlinarith [mul_le_mul_of_nonneg_left hb₁ (sq_nonneg K),one_le_pow₀ (n := 2) hK]

end Data

end Curvature.ProductSlab
