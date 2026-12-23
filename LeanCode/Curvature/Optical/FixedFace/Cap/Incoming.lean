import Curvature.Optical.FixedFace.Cap.IncomingPointwise
import Curvature.Optical.FixedFace.EnergyProjections

/-!
# The incoming derivatives on the good curvature row

Lemma `st:fd109-1:energy-incoming`. Integrate the pointwise bounds. The curvature row, the lapse
Hessian, `|k|²` and the derivative of k along L are of size η in `L²`. The mixed estimate bounds the
fourth power norm of ζ, so by Hölder the products `|w_B||k|` are of size η as well.
-/

open Filter Function Module Set MeasureTheory
open scoped ContDiff Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open AngularGeometry (one)
open Bel (ChartPoint ChartSpace)
open Cylinder (Base domain)
open Lapse.Framed (len len_nonneg)
open Projection
open Sharp.Frame (SlabField Smooth)

namespace Charts

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} {C : Charts B K} {v : ℝ} {s : ℝ}
  {hs : s ∈ Ioc 0 S}

local notation "𝓗" => C.plane v hs

theorem zeta_field_smooth (hs : s ∈ Ioc 0 S) :
    Smooth s (C.faceField v fun p => one (C.zeta p)) :=
  C.faceField_smooth v hs (one_smooth C.zeta_smooth)

/-- The square norm of the bound for both incoming derivatives. -/
theorem Sources.incoming {e a b w : ℝ} (H : C.Sources v hs e) (he : 0 ≤ e) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hG : eLpNorm (C.curvatureSize v hs) 2 (𝓗).ν ≤ ENNReal.ofReal b)
    (hk : eLpNorm (fun z => √(C.spatialSq v hs z)) 2 (𝓗).ν ≤ ENNReal.ofReal a)
    (hζ : eLpNorm ((𝓗).length (C.faceField v fun p => one (C.zeta p))) 4 (𝓗).ν ≤
      ENNReal.ofReal w) :
    eLpNorm (C.incomingSize v hs) 2 (𝓗).ν ≤
      ENNReal.ofReal (16 * b + 2 * e ^ 2 + (4 * e + a) + 2 * ((2 * w + 2 * e) * e)) := by
  have hkc := C.face_continuous v hs (len_on (U := secondEntries B) fun p => B.kk_smooth p.1 p.2)
  have m₁ : AEStronglyMeasurable (C.curvatureSize v hs) (𝓗).ν :=
    C.ν_measurable v hs (continuousOn_finsetSum _ fun i _ => C.curvatureSizes_continuous v hs i)
  have m₂ := C.ν_measurable v hs (hkc.pow 2)
  have m₃ := C.ν_measurable v hs (C.face_continuous v hs
    (B.hessianLength_continuous B.lapse_smooth))
  have m₄ := C.ν_measurable v hs (C.spatialSq_continuous v hs).sqrt
  have m₅ := C.ν_measurable v hs ((𝓗).length_continuous
    (zeta_field_smooth (C := C) (v := v) hs))
  have m₆ := C.ν_measurable v hs (C.fieldSize_continuous v hs)
  have m₇ := C.ν_measurable v hs hkc
  have h₁ := combination_norm m₁ m₂ (c := 16) (d := 2) (by norm_num) zero_le_two hb (sq_nonneg e)
    hG (square_norm he H.second_four)
  have h₂ := combination_norm m₃ m₄ (c := 4) (d := 1) (by norm_num) zero_le_one he ha H.hessian hk
  have h₃ : eLpNorm (fun z => 2 * (𝓗).length (C.faceField v fun p => one (C.zeta p)) z +
      C.fieldSize v z) 4 (𝓗).ν ≤ ENNReal.ofReal (2 * w + 2 * e) := by
    refine (eLpNorm_add_le (m₅.const_mul 2) m₆ (by norm_num)).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ((eLpNorm_const_smul (2:ℝ) _ 4 (𝓗).ν).trans_le ?_) (H.field he).2
    rw [Real.enorm_eq_ofReal zero_le_two,ENNReal.ofReal_mul zero_le_two]
    exact mul_le_mul_right hζ _
  have m₈ := (m₅.const_mul 2).add m₆
  have h₄ := product_norm m₈ m₇ (by positivity) h₃ H.second_four
  have n₁ := (m₁.const_mul 16).add (m₂.const_mul 2)
  have n₂ := (m₃.const_mul 4).add (m₄.const_mul 1)
  have h₅ := combination_norm n₁ n₂ zero_le_one zero_le_one (by positivity) (by positivity) h₁ h₂
  have h₆ := combination_norm ((n₁.const_mul 1).add (n₂.const_mul 1)) (m₈.mul m₇) zero_le_one
    zero_le_two (by positivity) (by positivity) h₅ h₄
  refine (le_of_eq (congrArg (fun f => eLpNorm f 2 (𝓗).ν) (funext fun z => ?_))).trans
    (h₆.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))))
  rw [incomingSize,remainder,incomingProduct]
  simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
  ring

end Charts

/-- **Lemma** `st:fd109-1:energy-incoming`. The fields are `∇^P_B κ` and `Bδ` with `B = T-V`, the
curvature size is the one of the good row, and `F.plane.E` is the sum of the three bulk norms of ζ
for `n dt dA_t` and of its two norms on the initial section. -/
theorem energy_incoming (K Λ : ℝ) (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) : ∃ c : ℝ, 0 < c ∧
    ∀ (S η : ℝ) (B : Lapse.Data S Λ η) (C : Charts B K) (v s h : ℝ) (F : Face C v s h),
      eLpNorm (C.curvatureSize v F.time) 2 F.plane.ν ≤ ENNReal.ofReal η →
        F.plane.E (C.faceField v fun p => one (C.zeta p)) ≤ ENNReal.ofReal (h + K*η) →
          eLpNorm (F.plane.length (C.faceField v C.incomingKappa)) 2 F.plane.ν +
            eLpNorm (fun z => C.incomingDelta (C.faceIn v z)) 2 F.plane.ν ≤
              ENNReal.ofReal (c*η) := by
  obtain ⟨c₁,h₁,H₁⟩ := cylinder_energy K Λ hK hΛ
  obtain ⟨c₂,h₂,H₂⟩ := bulk_sources K Λ hK hΛ
  have hK₀ := zero_lt_one.trans_le hK
  have hf := PlaneEnergy.firstCost_pos hK
  let w := PlaneEnergy.firstCost K * (1 + K)
  have hw : 0 < w := by positivity
  let q := 16 + 2 * c₂ ^ 2 + (4 * c₂ + c₁) + 2 * ((2 * w + 2 * c₂) * c₂)
  refine ⟨3 * q,by positivity,fun S η B C v s h F hG hζ => ?_⟩
  have hη := B.range.1
  have hη₁ := B.range.2
  have e₁ : 0 ≤ c₁ * η := mul_nonneg h₁.le hη
  have e₂ : 0 ≤ c₂ * η := mul_nonneg h₂.le hη
  have hk := le_add_self.trans (H₁ S η B C v s h F hG)
  have hz : eLpNorm (F.plane.length (C.faceField v fun p => one (C.zeta p))) 4 F.plane.ν ≤
      ENNReal.ofReal w := by
    refine (le_add_self.trans (F.plane.first_four
      (Charts.zeta_field_smooth F.time))).trans ((mul_le_mul_right hζ _).trans ?_)
    rw [← ENNReal.ofReal_mul hf.le]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add
      (F.small.2.trans (by norm_num)) (mul_le_of_le_one_right hK₀.le hη₁)) hf.le)
  have hq : eLpNorm (C.incomingSize v F.time) 2 F.plane.ν ≤ ENNReal.ofReal (q * η) := by
    refine ((H₂ S η B C v s h F).incoming e₂ e₁ hη hw.le hG hk hz).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h₃ : (c₂ * η) ^ 2 ≤ c₂ ^ 2 * η := by
      rw [mul_pow,sq η]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hη hη₁) (sq_nonneg _)
    have h₄ : (2 * w + 2 * (c₂ * η)) * (c₂ * η) ≤ (2 * w + 2 * c₂) * c₂ * η := by
      rw [mul_assoc (2 * w + 2 * c₂)]
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right h₂.le hη₁) zero_le_two)) e₂
    change _ ≤ (16 + 2 * c₂ ^ 2 + (4 * c₂ + c₁) + 2 * ((2 * w + 2 * c₂) * c₂)) * η
    linarith only [h₃,h₄]
  have g₁ : eLpNorm (F.plane.length (C.faceField v C.incomingKappa)) 2 F.plane.ν ≤
      ENNReal.ofReal (2 * (q * η)) := by
    refine (eLpNorm_mono_ae_real (g := fun z => 2 * C.incomingSize v F.time z) ?_).trans ?_
    · filter_upwards [C.ν_domain v F.time] with z hz
      exact (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le (C.incomingKappa_le v F.time hz)
    · refine (eLpNorm_const_smul (2:ℝ) (C.incomingSize v F.time) 2 F.plane.ν).trans_le ?_
      rw [Real.enorm_eq_ofReal zero_le_two,ENNReal.ofReal_mul zero_le_two]
      exact mul_le_mul_right hq _
  have g₂ : eLpNorm (fun z => C.incomingDelta (C.faceIn v z)) 2 F.plane.ν ≤
      ENNReal.ofReal (q * η) := by
    refine (eLpNorm_mono_ae_real ?_).trans hq
    filter_upwards [C.ν_domain v F.time] with z hz
    exact C.incomingDelta_le v F.time hz
  have hq₀ : 0 ≤ q * η := mul_nonneg (by positivity) hη
  refine (add_le_add g₁ g₂).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) hq₀]
  exact congrArg ENNReal.ofReal (by ring)

end Curvature.Optical.FixedFace
