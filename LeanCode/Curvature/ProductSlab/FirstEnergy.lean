import Curvature.ProductSlab.FluxBound
import Curvature.ProductSlab.Mixed

/-!
# First energy for a real test

Lemma `st:fd156-1:first`. The cap and face bounds of the balance contain the integral of the
absolute bulk. Its boost part is a product of `e_i φ` with a multiplier contraction, the lapse
part is bounded by the supremum of `|a|`, and the forcing by its norm in `L¹_t L²`. All terms
are finite, so the smallness of the coefficients absorbs the first two parts.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (arraySq Test connection)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

section Algebra

/-- The absorption step of the first energy estimate. -/
theorem first_algebra {U V I G E B β b : ℝ} (hI : 0 ≤ I) (hG : 0 ≤ G) (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (h₁ : U ^ 2 ≤ 2 * E + 2 * B) (h₂ : V ^ 2 ≤ 2 * E + 4 * B)
    (h₃ : 4 * E ≤ 2 * I ^ 2) (h₄ : B ≤ 3 * (β * (V + U)) * U + b * U * U + G * U)
    (h₅ : 6 * (6 * β + b) ≤ 1/2) : √2 * U + √2 * V ≤ 24 * (I + G) := by
  have h₆ : β * ((V + U) * U) ≤ β * (2 * (U ^ 2 + V ^ 2)) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (U - V)]) hβ
  have h₇ : b * (U * U) ≤ b * (U ^ 2 + V ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg V]) hb
  have h₈ : 6 * (6 * β + b) * (U ^ 2 + V ^ 2) ≤ 1/2 * (U ^ 2 + V ^ 2) :=
    mul_le_mul_of_nonneg_right h₅ (by positivity)
  have h₉ : 6 * (G * U) ≤ 1/4 * (U ^ 2 + V ^ 2) + 36 * G ^ 2 := by
    nlinarith [sq_nonneg (U / 2 - 6 * G),sq_nonneg V]
  have hX : U ^ 2 + V ^ 2 ≤ 8 * I ^ 2 + 144 * G ^ 2 := by nlinarith
  refine le_of_sq_le_sq ?_ (by positivity)
  have hs : (√2 * U + √2 * V) ^ 2 = 2 * (U + V) ^ 2 := by
    rw [← mul_add,mul_pow,Real.sq_sqrt zero_le_two]
  rw [hs]
  nlinarith [sq_nonneg (U - V),mul_nonneg hI hG,sq_nonneg I]

/-- Two norms with bounded square sum. -/
theorem sum_le_of_squares {x y : ℝ≥0∞} {R : ℝ} (hR : 0 ≤ R)
    (h : x ^ 2 + y ^ 2 ≤ ENNReal.ofReal (R ^ 2)) : x + y ≤ ENNReal.ofReal (√2 * R) := by
  have hx : x ≠ ⊤ := fun hx => by simp [hx] at h
  have hy : y ≠ ⊤ := fun hy => by simp [hy] at h
  lift x to NNReal using hx
  lift y to NNReal using hy
  rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_coe_nnreal (p := y),
    ← ENNReal.ofReal_add x.coe_nonneg y.coe_nonneg]
  rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_coe_nnreal (p := y),
    ← ENNReal.ofReal_pow x.coe_nonneg,← ENNReal.ofReal_pow y.coe_nonneg,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  refine ENNReal.ofReal_le_ofReal (le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow,Real.sq_sqrt zero_le_two]
  nlinarith [sq_nonneg ((x:ℝ) - y)]

end Algebra

namespace Data

variable {S : ℝ} {D : Data S} {W : Window S} {b β : ℝ} {f : W.J × Space → ℝ}

/-- The bulk as a sum of three products. -/
theorem workForm_split (q : W.J × Space) : workForm (D.setting W) f q =
    (D.setting W).box f q * (D.setting W).T f q -
      ∑ i : Fin 3, (D.setting W).d f q i * D.contraction W 0 i.succ f q -
      (D.setting W).dotA f q * (D.setting W).T f q := by
  have h (i j : Fin 3) : connection (D.setting W) j.succ q 0 i.succ = (D.setting W).k j i q :=
    ((D.setting W).spatial_boost j i q).2.2
  simp only [workForm,Framed.contraction,h,Connection.Setting.dotA,Finset.mul_sum,Finset.sum_mul,
    mul_assoc]

theorem contraction_continuous (hf : SmoothScalar A f) (α γ : Fin 4) :
    Continuous (D.contraction W α γ f) := continuous_finsetSum _ fun j _ =>
  (scalar_continuous (smooth_connection (D.setting W) j.succ α γ)).mul
    (scalar_continuous (smooth_d (D.setting W) hf j))

/-- The bulk integral in terms of the slice norms, the multiplier norm and the forcing. -/
theorem work_le (hn : ∀ q, D.n W q ≤ 1) (hc : D.Coefficients W b) (hm : D.Multiplier W β)
    (hf : Test A f) {U M : ℝ≥0∞} (hd : ∀ t, D.norm W 2 (gradLen (D.setting W) f) t ≤ U)
    (hT : ∀ t, D.norm W 2 (timeLen (D.setting W) f) t ≤ U) (hM : D.multiplierNorm W f ≤ M) :
    D.work W f ≤ 3 * (ENNReal.ofReal β * M) * U + ENNReal.ofReal b * U * U +
      D.mixed W 1 2 ((D.setting W).box f) * U := by
  have cT := scalar_continuous (smooth_T (D.setting W) hf.smooth)
  have cF := scalar_continuous (Atoms.smooth_box (D.setting W) hf.smooth)
  have cd i := scalar_continuous (smooth_d (D.setting W) hf.smooth i)
  have cc i := contraction_continuous (D := D) (W := W) hf.smooth 0 (Fin.succ i)
  have ca : Continuous ((D.setting W).dotA f) := continuous_finsetSum _ fun i _ =>
    (scalar_continuous ((D.setting W).smooth_a i)).mul (cd i)
  have h12 : (1:ℝ≥0∞)⁻¹ = 2⁻¹ + 2⁻¹ := by rw [ENNReal.inv_two_add_inv_two,inv_one]
  have hT' (t) : D.norm W 2 ((D.setting W).T f) t ≤ U := (eLpNorm_norm _).symm.trans_le (hT t)
  have vT : D.total W 2 ((D.setting W).T f) ≤ U :=
    D.total_le W hn cT.enorm.measurable two_ne_zero ENNReal.ofNat_ne_top hT'
  have vg : D.total W 2 (gradLen (D.setting W) f) ≤ U := D.total_le W hn
    (gradLen_continuous _ hf.smooth).enorm.measurable two_ne_zero ENNReal.ofNat_ne_top hd
  have vd (i : Fin 3) : D.total W 2 (fun q => (D.setting W).d f q i) ≤ U :=
    (eLpNorm_mono_real fun q => abs_le_length ((D.setting W).d f q) i).trans vg
  have va : D.total W 2 ((D.setting W).dotA f) ≤ ENNReal.ofReal b * U := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun q => ?_) 2).trans
      (mul_le_mul_right vg _)
    rw [Real.norm_of_nonneg (gradLen_nonneg _ _ _)]
    exact (dot_le _ _).trans (mul_le_mul_of_nonneg_right (hc.slices.2 q) (Real.sqrt_nonneg _))
  have h₁ : D.total W 1 (fun q => (D.setting W).box f q * (D.setting W).T f q) ≤
      D.mixed W 1 2 ((D.setting W).box f) * U :=
    D.total_product W hn cF cT one_ne_zero ENNReal.one_ne_top one_le_two h12 hT'
  have h₂ (i : Fin 3) : D.total W 1 (fun q => (D.setting W).d f q i *
      D.contraction W 0 i.succ f q) ≤ U * (ENNReal.ofReal β * M) :=
    (Background.holder h12 (cd i).aestronglyMeasurable (cc i).aestronglyMeasurable).trans
      (mul_le_mul' (vd i) ((hm.bound _ _ f hf).trans (mul_le_mul_right hM _)))
  have h₃ : D.total W 1 (fun q => (D.setting W).dotA f q * (D.setting W).T f q) ≤
      ENNReal.ofReal b * U * U :=
    (Background.holder h12 ca.aestronglyMeasurable cT.aestronglyMeasurable).trans
      (mul_le_mul' va vT)
  have h₄ : D.total W 1 (∑ i : Fin 3, fun q => (D.setting W).d f q i *
      D.contraction W 0 i.succ f q) ≤ 3 * (ENNReal.ofReal β * M) * U := by
    refine (eLpNorm_sum_le (fun i _ => ((cd i).mul (cc i)).aestronglyMeasurable) le_rfl).trans ?_
    refine (Finset.sum_le_sum fun i _ => h₂ i).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  have hw : D.work W f = D.total W 1 ((fun q => (D.setting W).box f q * (D.setting W).T f q) -
      (∑ i : Fin 3, fun q => (D.setting W).d f q i * D.contraction W 0 i.succ f q) -
      fun q => (D.setting W).dotA f q * (D.setting W).T f q) := by
    rw [Framed.work,Framed.total,eLpNorm_one_eq_lintegral_enorm]
    refine lintegral_congr fun q => congrArg _ ?_
    rw [workForm_split,Pi.sub_apply,Pi.sub_apply,Finset.sum_apply]
  have m₂ : Continuous (∑ i : Fin 3, fun q => (D.setting W).d f q i *
      D.contraction W 0 i.succ f q) := by
    rw [Finset.sum_fn]
    exact continuous_finsetSum _ fun i _ => (cd i).mul (cc i)
  rw [hw]
  refine (eLpNorm_sub_le ((cF.mul cT).sub m₂).aestronglyMeasurable
    (ca.mul cT).aestronglyMeasurable le_rfl).trans ?_
  refine (add_le_add ((eLpNorm_sub_le (cF.mul cT).aestronglyMeasurable m₂.aestronglyMeasurable
    le_rfl).trans (add_le_add h₁ h₄)) h₃).trans_eq ?_
  ring

/-- **Lemma** `st:fd156-1:first`. First energy for a real test, with data at any time s. -/
theorem first_energy (hB : D.Balance W) (hn : ∀ q, D.n W q ≤ 1) (hc : D.Coefficients W b)
    (hm : D.Multiplier W β) (hs : 6 * (6 * β + b) ≤ 1/2) (hf : Test A f) (s : W.J) :
    (⨆ t, D.norm W 2 (gradLen (D.setting W) f) t + D.norm W 2 (timeLen (D.setting W) f) t) +
      (⨆ H : Face D W, H.norm 2 (H.screen f) + H.norm 2 (H.ray f)) ≤
    24 * (D.norm W 2 (gradLen (D.setting W) f) s + D.norm W 2 (timeLen (D.setting W) f) s +
      D.mixed W 1 2 ((D.setting W).box f)) := by
  rcases eq_or_ne (D.mixed W 1 2 ((D.setting W).box f)) ⊤ with hG | hG
  · rw [hG,add_top,ENNReal.mul_top (by norm_num)]
    exact le_top
  obtain ⟨hw,hE,-,hle,hface,-⟩ := D.cap_balance W hf hB
  set 𝒰 : ℝ≥0∞ := ⨆ t, D.energy W f t with h𝒰
  set 𝒱 : ℝ≥0∞ := ⨆ H : Face D W, H.norm 2 (H.screen f) ^ 2 + H.norm 2 (H.ray f) ^ 2 with h𝒱
  have hU₀ : 𝒰 ≤ D.energy W f s + D.work W f := iSup_le fun t => hle s t
  have hV₀ : 𝒱 ≤ 2 * D.energy W f s + 4 * D.work W f := iSup_le fun H => hface s H
  have hU₁ : 𝒰 ≠ ⊤ := (hU₀.trans_lt (ENNReal.add_lt_top.mpr ⟨hE s,hw⟩)).ne
  have hV₁ : 𝒱 ≠ ⊤ := (hV₀.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by simp) (hE s),ENNReal.mul_lt_top (by simp) hw⟩)).ne
  set U : ℝ := √(2 * 𝒰.toReal) with hU
  set V : ℝ := √𝒱.toReal with hV
  have hU₂ : ENNReal.ofReal (U ^ 2) = 2 * 𝒰 := by
    rw [hU,Real.sq_sqrt (by positivity),ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_toReal hU₁,
      ENNReal.ofReal_ofNat]
  have hV₂ : ENNReal.ofReal (V ^ 2) = 𝒱 := by
    rw [hV,Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hV₁]
  have hU₃ : 0 ≤ U := Real.sqrt_nonneg _
  have hV₃ : 0 ≤ V := Real.sqrt_nonneg _
  have hs₂ (t) : D.norm W 2 (gradLen (D.setting W) f) t ^ 2 +
      D.norm W 2 (timeLen (D.setting W) f) t ^ 2 = 2 * D.energy W f t := by
    rw [Framed.energy,← mul_assoc,one_div,ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
      one_mul]
  have hu (t) : D.norm W 2 (gradLen (D.setting W) f) t ^ 2 +
      D.norm W 2 (timeLen (D.setting W) f) t ^ 2 ≤ ENNReal.ofReal (U ^ 2) := by
    rw [hs₂,hU₂]
    exact mul_le_mul_right (le_iSup (D.energy W f) t) _
  have hv (H : Face D W) : H.norm 2 (H.screen f) ^ 2 + H.norm 2 (H.ray f) ^ 2 ≤
      ENNReal.ofReal (V ^ 2) := by
    rw [hV₂]
    exact le_iSup (fun H : Face D W => H.norm 2 (H.screen f) ^ 2 + H.norm 2 (H.ray f) ^ 2) H
  have part {x y : ℝ≥0∞} {R : ℝ} (hR : 0 ≤ R) (h : x ^ 2 + y ^ 2 ≤ ENNReal.ofReal (R ^ 2)) :
      x ≤ ENNReal.ofReal R ∧ y ≤ ENNReal.ofReal R := by
    rw [ENNReal.ofReal_pow hR] at h
    exact ⟨(ENNReal.pow_le_pow_left_iff two_ne_zero).mp (le_self_add.trans h),
      (ENNReal.pow_le_pow_left_iff two_ne_zero).mp (le_add_self.trans h)⟩
  have hM : D.multiplierNorm W f ≤ ENNReal.ofReal (V + U) := by
    rw [ENNReal.ofReal_add hV₃ hU₃]
    exact add_le_add (iSup_le fun H => (part hV₃ (hv H)).1) (iSup_le fun t => (part hU₃ (hu t)).1)
  have hwork := work_le hn hc hm hf (fun t => (part hU₃ (hu t)).1) (fun t => (part hU₃ (hu t)).2) hM
  set G : ℝ := (D.mixed W 1 2 ((D.setting W).box f)).toReal with hGr
  have hG₀ : 0 ≤ G := ENNReal.toReal_nonneg
  have hG₁ : D.mixed W 1 2 ((D.setting W).box f) = ENNReal.ofReal G :=
    (ENNReal.ofReal_toReal hG).symm
  set g := D.norm W 2 (gradLen (D.setting W) f) s with hg
  set τ := D.norm W 2 (timeLen (D.setting W) f) s with hτ
  have hgτ : g ≠ ⊤ ∧ τ ≠ ⊤ :=
    ⟨((part hU₃ (hu s)).1.trans_lt ENNReal.ofReal_lt_top).ne,
      ((part hU₃ (hu s)).2.trans_lt ENNReal.ofReal_lt_top).ne⟩
  have h₁ : U ^ 2 ≤ 2 * (D.energy W f s).toReal + 2 * (D.work W f).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hE s).ne,hw.ne⟩) hU₀
    rw [ENNReal.toReal_add (hE s).ne hw.ne] at h
    rw [hU,Real.sq_sqrt (by positivity)]
    linarith
  have h₂ : V ^ 2 ≤ 2 * (D.energy W f s).toReal + 4 * (D.work W f).toReal := by
    have ht₁ : 2 * D.energy W f s ≠ ⊤ := ENNReal.mul_ne_top (by simp) (hE s).ne
    have ht₂ : 4 * D.work W f ≠ ⊤ := ENNReal.mul_ne_top (by simp) hw.ne
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ht₁,ht₂⟩) hV₀
    rw [ENNReal.toReal_add ht₁ ht₂,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofNat,
      ENNReal.toReal_ofNat] at h
    rwa [hV,Real.sq_sqrt ENNReal.toReal_nonneg]
  have h₃ : 4 * (D.energy W f s).toReal ≤ 2 * (g.toReal + τ.toReal) ^ 2 := by
    have h := congrArg ENNReal.toReal (hs₂ s)
    rw [ENNReal.toReal_add (ENNReal.pow_ne_top hgτ.1) (ENNReal.pow_ne_top hgτ.2),ENNReal.toReal_pow,
      ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_ofNat] at h
    nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := g)) (ENNReal.toReal_nonneg (a := τ))]
  have hβ := hm.nonneg
  have hb := hc.nonneg
  have h₄ : (D.work W f).toReal ≤ 3 * (β * (V + U)) * U + b * U * U + G * U := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hwork.trans_eq ?_)
    have e₁ : ENNReal.ofReal (3 * (β * (V + U)) * U) =
        3 * (ENNReal.ofReal β * ENNReal.ofReal (V + U)) * ENNReal.ofReal U := by
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul hβ,ENNReal.ofReal_ofNat]
    have e₂ : ENNReal.ofReal (b * U * U) = ENNReal.ofReal b * ENNReal.ofReal U *
        ENNReal.ofReal U := by rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hb]
    rw [hG₁,ENNReal.ofReal_add (p := 3 * (β * (V + U)) * U + b * U * U) (q := G * U)
      (by positivity) (by positivity),ENNReal.ofReal_add (p := 3 * (β * (V + U)) * U)
      (q := b * U * U) (by positivity) (by positivity),e₁,e₂,ENNReal.ofReal_mul hG₀]
  have h := first_algebra (I := g.toReal + τ.toReal) (by positivity) hG₀ hβ hb h₁ h₂ h₃ h₄ hs
  refine (add_le_add (iSup_le fun t => sum_le_of_squares hU₃ (hu t))
    (iSup_le fun H => sum_le_of_squares hV₃ (hv H))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (by positivity) hG₀,ENNReal.ofReal_add
    (by positivity) (by positivity),ENNReal.ofReal_toReal hgτ.1,ENNReal.ofReal_toReal hgτ.2,← hG₁,
    ENNReal.ofReal_ofNat]

end Data
end Curvature.ProductSlab
