import Curvature.Sharp.ProductEnvelope.Sum
import Curvature.Sharp.Setting.Action

/-!
# Sobolev and Besov products with one uniform constant

The identity on L¹ + L² recovers the actual pointwise product
from its weighted frequency representative, also at order zero.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Sharp.ProductEnvelope
open Fractional (mass)
open Sobolev (L2Class Hs)

variable {a b r : ℝ} (C : Cutoff)

def cost := √2 * (14:ℝ)^(5/2:ℝ) * constant 1 * mass (3/4) ^ 2

theorem mass_one_le : 1 ≤ mass (3/4) := by
  have hp := Fractional.ratio_lt (by constructor <;> norm_num : (3/4:ℝ) ∈ Ioo (0:ℝ) 1)
  rw [mass,one_le_div (sub_pos.mpr hp)]
  linarith [Fractional.ratio_pos (3/4)]

theorem cost_one_le : 1 ≤ cost := by
  refine one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ?_ ?_)
      (constant_one_le 1)) (one_le_pow₀ mass_one_le)
  · exact Real.one_le_sqrt.mpr (by norm_num)
  · exact Real.one_le_rpow (by norm_num) (by norm_num)

theorem cost_pos : 0 < cost := zero_lt_one.trans_le cost_one_le

theorem nonneg (ha : a ∈ Icc (1/2:ℝ) 1) : 0 ≤ a := (by norm_num : (0:ℝ) ≤ 1/2).trans ha.1

theorem output_nonneg (ha : a ∈ Icc (1/2:ℝ) 1) (hb : b ∈ Icc (1/2:ℝ) 1)
    (hr : r = (a-1/2)/2 + (b-1/2)/2) : 0 ≤ r := by linarith [ha.1,hb.1]

theorem size (ha : a ∈ Icc (1/2:ℝ) 1) (hb : b ∈ Icc (1/2:ℝ) 1)
    (hr : r = (a-1/2)/2 + (b-1/2)/2) (v : H a ℂ) (w : H b ℂ) :
    let z := l1 ℂ (multiply (Hs.physical (nonneg ha) v) (Hs.physical (nonneg hb) w))
    weightedSize C r z ≤ ENNReal.ofReal cost * ‖v‖ₑ * ‖w‖ₑ ∧
    hSize r z.frequency ≤ ENNReal.ofReal cost * ‖v‖ₑ * ‖w‖ₑ := by
  intro z
  have hr' := output_nonneg ha hb hr
  have hc := constant_pos 1
  have hp : 1 ≤ √2 * (14:ℝ)^r := one_le_mul_of_one_le_of_one_le
    (Real.one_le_sqrt.mpr (by norm_num)) (Real.one_le_rpow (by norm_num) hr')
  have he : √2 * (14:ℝ)^r * (constant 1 * mass (3/4)^2 * (14:ℝ)^(a+b)) ≤ cost := by
    calc
      _ = √2 * (14:ℝ)^(r+(a+b)) * constant 1 * mass (3/4)^2 := by
        rw [Real.rpow_add (by norm_num : (0:ℝ) < 14) r (a+b)]
        ring
      _ ≤ _ := by
        unfold cost
        gcongr
        · norm_num
        · linarith [ha.2,hb.2]
  have h : ENNReal.ofReal (√2 * (14:ℝ)^r) * weightedSize C r z ≤
      ENNReal.ofReal cost * ‖v‖ₑ * ‖w‖ₑ := by
    refine (mul_le_mul_right (sum_bound_Hs C ha hb hr v w (nonneg ha) (nonneg hb)) _).trans ?_
    rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (zero_le_one.trans hp)]
    exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal he) _) _
  exact ⟨(le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr hp)).trans h,
    (square_lower C hr' z).trans h⟩

theorem realize {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (hr : 0 ≤ r) (u : L1Class E) (hu : hSize r (l1 E u).frequency < ⊤) :
    ∃ z : H r E, ⇑(Hs.physical hr z) =ᵐ[volume] u ∧ ‖z‖ₑ = hSize r (l1 E u).frequency := by
  obtain ⟨z,hz,_⟩ := (finite_iff (l1 E u).measurable_frequency).mp hu
  have he : l1 E u = l2 E (Hs.physical hr z) :=
    Hs.frequency_ext (hz.symm.trans ((Hs.fourier_physical hr z).symm.trans (frequency_l2 _).symm))
  have h := (sum_injective (f := u) (f' := 0) (g := 0) (g' := Hs.physical hr z)).mp
    (by simpa using he)
  refine ⟨z,?_,(hSize_frequency z).symm.trans (hSize_congr r hz)⟩
  filter_upwards [h,Lp.coeFn_zero E 1 (volume : Measure X),
    Lp.coeFn_zero E 2 (volume : Measure X)] with x hx h1 h2
  simpa only [Pi.add_apply,h1,h2,Pi.zero_apply,zero_add,add_zero] using hx.symm

include C in
theorem product (ha : a ∈ Icc (1/2:ℝ) 1) (hb : b ∈ Icc (1/2:ℝ) 1)
    (hr : r = (a-1/2)/2 + (b-1/2)/2) (v : H a ℂ) (w : H b ℂ) :
    ∃ z : H r ℂ, ⇑(Hs.physical (output_nonneg ha hb hr) z) =ᵐ[volume]
        (fun x => Hs.physical (nonneg ha) v x * Hs.physical (nonneg hb) w x) ∧
      ‖z‖ ≤ cost * ‖v‖ * ‖w‖ := by
  have h := (size C ha hb hr v w).2
  have ht := ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := cost))
    (enorm_lt_top (x := v))) (enorm_lt_top (x := w))
  obtain ⟨z,hz,he⟩ := realize (output_nonneg ha hb hr) _ (h.trans_lt ht)
  refine ⟨z,hz.trans (multiply_ae _ _),?_⟩
  have hn := ENNReal.toReal_mono ht.ne (he.trans_le h)
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal cost_pos.le,toReal_enorm] using hn

theorem half : (1/2:ℝ) ∈ Icc (1/2:ℝ) 1 := ⟨le_rfl,by norm_num⟩

theorem besov (v w : H (1/2) ℂ) :
    spatialBesov C (l1 ℂ (multiply (Hs.physical (nonneg half) v) (Hs.physical (nonneg half) w))) ≤
      ENNReal.ofReal cost * ‖v‖ₑ * ‖w‖ₑ := by
  simpa [weightedSize,spatialBesov] using (size C half half (r := 0) (by norm_num) v w).1

include C in
theorem four (v : H (1/2) ℂ) :
    eLpNorm (Hs.physical (nonneg half) v) 4 volume ≤ ENNReal.ofReal cost * ‖v‖ₑ := by
  obtain ⟨z,hz,hn⟩ := product C half half (r := 0) (by norm_num) v v
  let f := Hs.physical (nonneg half) v
  have he : eLpNorm f 4 volume ^ 2 = ‖z‖ₑ := by
    have h := eLpNorm_norm_rpow (p := 2) (μ := volume) f (by norm_num : (0:ℝ) < 2)
    norm_num [ENNReal.rpow_two,Real.rpow_two] at h
    have ha : eLpNorm (fun x => ‖f x‖ ^ 2) 2 volume = ‖Hs.physical le_rfl z‖ₑ := by
      rw [Lp.enorm_def,eLpNorm_congr_ae hz]
      apply eLpNorm_congr_norm_ae
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _),norm_mul,sq]
    rw [Hs.physical_zero,← ofReal_norm,LinearIsometryEquiv.norm_map,ofReal_norm] at ha
    exact h.symm.trans ha
  change eLpNorm f 4 volume ≤ _
  apply (ENNReal.strictMono_rpow_of_pos (by norm_num : (0:ℝ) < 2)).le_iff_le.mp
  have hc := cost_pos
  rw [ENNReal.rpow_two,ENNReal.rpow_two,he,← ofReal_norm,← ofReal_norm,
    ← ENNReal.ofReal_mul cost_pos.le,← ENNReal.ofReal_pow (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have ht := mul_le_mul_of_nonneg_right cost_one_le (mul_nonneg hc.le (sq_nonneg ‖v‖))
  exact hn.trans (by nlinarith only [ht])

end Curvature.Sharp.ProductEnvelope
