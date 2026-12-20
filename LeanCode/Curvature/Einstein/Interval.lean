import Curvature.Wave.Background.Interval

/-!
# Banach-valued integrals over a closed interval

Lemma 27.3 (`st:xb-029:interval`). Use the clamped representative of
Lemma 29.3. The increment requires a derivative on the interior only.
-/

open MeasureTheory Set
open Curvature.CurveIntegral

namespace Curvature.Einstein

variable {a b : ℝ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem interval_integral (hab : a ≤ b) (f : C(Icc a b, E)) {u v : Icc a b} (huv : u ≤ v)
    (L : E →L[ℝ] F) :
    IntegrableOn (extend hab f) (Icc (u : ℝ) v) volume ∧
    CurveIntegral.integral hab f u v = (∫ t in Icc (u : ℝ) v, extend hab f t) ∧
    CurveIntegral.integral hab f u u = 0 ∧
    ‖CurveIntegral.integral hab f u v‖ ≤ (∫ t in Icc (u : ℝ) v, ‖extend hab f t‖) ∧
    L (CurveIntegral.integral hab f u v) = ∫ t in Icc (u : ℝ) v, L (extend hab f t) := by
  have huv' : (u : ℝ) ≤ v := huv
  have hi := CurveIntegral.intervalIntegrable hab f u v
  refine ⟨(continuous_extend hab f).continuousOn.integrableOn_Icc,
    (Wave.interval_bounds huv' _).2.1, CurveIntegral.integral_same hab f u,
    (CurveIntegral.norm_integral_le_integral_norm hab f huv).trans_eq
      (Wave.interval_bounds huv' _).2.1, ?_⟩
  exact (Wave.interval_linear L hi).1.trans (Wave.interval_bounds huv' _).2.1

theorem interval_primitive (hab : a < b) (f : C(Icc a b, E)) :
    ContDiffOn ℝ 1 (fun t => ∫ s in a..t, extend hab.le f s) (Icc a b) ∧
    ∀ t : Icc a b, HasDerivWithinAt (fun v => ∫ s in a..v, extend hab.le f s)
      (f t) (Icc a b) t := by
  obtain ⟨hc, hd⟩ := Wave.continuous_primitive hab (continuous_extend hab.le f).continuousOn
  exact ⟨hc, fun t => by simpa only [extend_coe] using hd t t.property⟩

/-- Neither endpoint needs a derivative hypothesis. This includes `u = v`. -/
theorem interval_increment (hab : a ≤ b) (g h : C(Icc a b, E))
    (hd : ∀ t : Icc a b, a < t.val → t.val < b →
      HasDerivWithinAt (extend hab g) (h t) (Icc a b) t)
    {u v : Icc a b} (huv : u ≤ v) :
    g v - g u = ∫ t in Icc (u : ℝ) v, extend hab h t := by
  have huv' : (u : ℝ) ≤ v := huv
  have hi (s : ℝ) (hs : s ∈ Ioo (u : ℝ) v) :
      HasDerivWithinAt (extend hab g) (extend hab h s) (Ioi s) s := by
    have ha := u.property.1.trans_lt hs.1
    have hb := hs.2.trans_le v.property.2
    let t : Icc a b := ⟨s, ha.le, hb.le⟩
    rw [show extend hab h s = h t from extend_coe hab h t]
    exact ((hd t ha hb).hasDerivAt (Icc_mem_nhds ha hb)).hasDerivWithinAt
  have he := Wave.right_fundamental huv' (continuous_extend hab g).continuousOn
    (continuous_extend hab h).continuousOn.integrableOn_Icc hi
  rw [extend_coe, extend_coe, (Wave.interval_bounds huv' _).2.1] at he
  exact he.symm

end Curvature.Einstein
