import Curvature.Heat.Setting.Symbols.Extension
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Heat symbols and their variation at positive times

For `st:heat-b:setting` and `st:heat-b:calculus`, the value at
the infinite endpoint is zero only at positive time. At zero time
the symbol is the constant one. The total definition uses one
also at unused negative parameter values.
-/

open Set Filter
open scoped Topology
noncomputable section

namespace Curvature.Heat


namespace Symbol

variable {s t a : ℝ}

theorem exp_limit (ht : 0 < t) : Tendsto (fun a : ℝ => Real.exp (-(t*a))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ht)

def heat (t : ℝ) : Symbol :=
  if ht : 0 < t then make (fun a => Real.exp (-(t*a))) 0 (by fun_prop) (exp_limit ht) else 1

@[simp] theorem heat_zero : heat 0 = 1 := dif_neg (lt_irrefl _)

theorem heat_val (ht : 0 ≤ t) (ha : 0 ≤ a) : val (heat t) a = Real.exp (-(t*a)) := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp
  · rw [heat,dif_pos h,make_val _ _ _ _ ha]

theorem heat_apply (ht : 0 < t) {r : Y} (hr : 0 < (r : ℝ)) :
    heat t r = Real.exp (-(t*((r:ℝ)⁻¹-1))) := by
  rw [heat,dif_pos ht,make_apply _ _ _ _ hr]

theorem heat_limit (ht : 0 < t) : limit (heat t) = 0 := by
  rw [heat,dif_pos ht,make_limit]

theorem heat_nonneg (t : ℝ) : 0 ≤ heat t := by
  by_cases ht : 0 < t
  · refine val_nonneg.mpr fun a ha => ?_
    rw [heat_val ht.le ha]
    exact (Real.exp_pos _).le
  · rw [heat,dif_neg ht]
    exact zero_le_one

theorem heat_le_one (t : ℝ) : heat t ≤ 1 := by
  by_cases ht : 0 < t
  · refine le_iff.mpr fun a ha => ?_
    rw [heat_val ht.le ha,val_one,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg ht.le ha)
  · rw [heat,dif_neg ht]

theorem norm_heat_le (t : ℝ) : ‖heat t‖ ≤ 1 := by
  apply (norm_le zero_le_one).mpr
  intro a ha
  rw [abs_of_nonneg (val_nonneg.mp (heat_nonneg t) a ha)]
  exact le_iff.mp (heat_le_one t) a ha

theorem heat_mul (hs : 0 ≤ s) (ht : 0 ≤ t) : heat s * heat t = heat (s+t) := by
  apply Symbol.ext
  intro a ha
  rw [val_mul,heat_val hs ha,heat_val ht ha,heat_val (add_nonneg hs ht) ha,← Real.exp_add]
  ring_nf

theorem exp_sub_le (hs : 0 < s) (hst : s ≤ t) (ha : 0 ≤ a) :
    |Real.exp (-(s*a)) - Real.exp (-(t*a))| ≤ (t-s)/s := by
  have he : Real.exp (-(t*a)) = Real.exp (-(s*a))*Real.exp (-((t-s)*a)) := by
    rw [← Real.exp_add]
    ring_nf
  have h₀ : Real.exp (-(t*a)) ≤ Real.exp (-(s*a)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hst ha))
  have h₁ : 1 - Real.exp (-((t-s)*a)) ≤ (t-s)*a := by
    linarith only [Real.one_sub_le_exp_neg ((t-s)*a)]
  have h₂ : Real.exp (-(s*a)) * (s*a) ≤ 1 := by
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [abs_of_nonneg (sub_nonneg.mpr h₀),he,← mul_one_sub,le_div_iff₀ hs]
  calc
    _ ≤ Real.exp (-(s*a)) * ((t-s)*a) * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le) hs.le
    _ = (t-s) * (Real.exp (-(s*a)) * (s*a)) := by ring
    _ ≤ t-s := mul_le_of_le_one_right (sub_nonneg.mpr hst) h₂

theorem heat_sub_le (hs : 0 < s) (hst : s ≤ t) :
    ‖heat s - heat t‖ ≤ (t-s)/s := by
  refine (norm_le (div_nonneg (sub_nonneg.mpr hst) hs.le)).mpr fun a ha => ?_
  rw [val_sub,heat_val hs.le ha,heat_val (hs.le.trans hst) ha]
  exact exp_sub_le hs hst ha

theorem continuousAt_heat (ht : 0 < t) : ContinuousAt heat t := by
  have hh : ∀ᶠ s in 𝓝 t, ‖heat s - heat t‖ ≤ |s-t|/(t/2) := by
    filter_upwards [Ioi_mem_nhds (half_lt_self ht)] with s hs
    change t/2 < s at hs
    rcases le_total s t with h|h
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
      exact (heat_sub_le ((half_pos ht).trans hs) h).trans
        (div_le_div_of_nonneg_left (sub_nonneg.mpr h) (half_pos ht) hs.le)
    · rw [norm_sub_rev,abs_of_nonneg (sub_nonneg.mpr h)]
      exact (heat_sub_le ht h).trans
        (div_le_div_of_nonneg_left (sub_nonneg.mpr h) (half_pos ht) (half_lt_self ht).le)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hh
  simpa using (show ContinuousAt (fun s : ℝ => |s-t|/(t/2)) t by fun_prop).tendsto

end Symbol
end Curvature.Heat
