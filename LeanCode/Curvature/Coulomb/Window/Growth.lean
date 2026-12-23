import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-!
# Affine integral growth

Lemma `st:fm042-1:integral-growth`. The primitive `w` of the affine inequality satisfies
`(e^{-C(v-s)} w(v))' ≤ C`. Only continuity on the closed interval is used. The sign of `N`
is not needed. The endpoint and the singleton interval are included.
-/

open Set MeasureTheory
noncomputable section

namespace Curvature.Coulomb.Window

theorem integral_growth {s b C : ℝ} {N : ℝ → ℝ} (hb : s ≤ b) (hC : 0 ≤ C)
    (hN : ContinuousOn N (Icc s b))
    (h : ∀ t ∈ Icc s b, N t ≤ N s + C * ∫ u in s..t, (1 + N u)) :
    ∀ t ∈ Icc s b, N t ≤ (N s + C * (t - s)) * Real.exp (C * (t - s)) := by
  intro t ht
  let n : ℝ → ℝ := IccExtend hb ((Icc s b).restrict N)
  have hn : Continuous n := (continuousOn_iff_continuous_restrict.mp hN).Icc_extend'
  have he : ∀ v ∈ Icc s b, n v = N v := fun v hv => IccExtend_of_mem hb _ hv
  let w : ℝ → ℝ := fun v => N s + C * ∫ u in s..v, (1 + n u)
  have hw (v : ℝ) : HasDerivAt w (C * (1 + n v)) v :=
    (((continuous_const.add hn).integral_hasStrictDerivAt s v).hasDerivAt.const_mul C).const_add _
  have hle : ∀ v ∈ Icc s b, n v ≤ w v := by
    intro v hv
    rw [he v hv]
    refine (h v hv).trans_eq ?_
    change _ = N s + C * _
    congr 2
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hv.1] at hu
    exact congrArg (1 + ·) (he u ⟨hu.1,hu.2.trans hv.2⟩).symm
  let e : ℝ → ℝ := fun v => Real.exp (-(C * (v - s)))
  have hde (v : ℝ) : HasDerivAt e (e v * -C) v := by
    have hd : HasDerivAt (fun v : ℝ => -(C * (v - s))) (-(C * 1)) v :=
      (((hasDerivAt_id v).sub_const s).const_mul C).neg
    rw [mul_one] at hd
    exact hd.exp
  let φ : ℝ → ℝ := fun v => e v * w v - C * (v - s)
  have hφ (v : ℝ) : HasDerivAt φ (e v * -C * w v + e v * (C * (1 + n v)) - C * 1) v :=
    ((hde v).mul (hw v)).sub (((hasDerivAt_id v).sub_const s).const_mul C)
  have hm : AntitoneOn φ (Icc s b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s b)
      (fun v _ => (hφ v).continuousAt.continuousWithinAt)
      (fun v _ => (hφ v).differentiableAt.differentiableWithinAt) fun v hv => ?_
    rw [(hφ v).deriv]
    have hv' := interior_subset hv
    have h₁ : e v ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hC (sub_nonneg.mpr hv'.1)))
    have h₂ : 0 < e v := Real.exp_pos _
    have h₃ := mul_nonneg (mul_nonneg h₂.le hC) (sub_nonneg.mpr (hle v hv'))
    have h₄ := mul_nonneg hC (sub_nonneg.mpr h₁)
    nlinarith
  have hs : φ s = N s := by simp [φ,e,w]
  have hh := hm (left_mem_Icc.mpr hb) ht ht.1
  rw [hs] at hh
  have hx : e t * Real.exp (C * (t - s)) = 1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hk : e t * w t ≤ N s + C * (t - s) := by
    change e t * w t - C * (t - s) ≤ N s at hh
    linarith
  calc N t = n t := (he t ht).symm
    _ ≤ w t := hle t ht
    _ = e t * w t * Real.exp (C * (t - s)) := by rw [mul_right_comm,hx,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le

end Curvature.Coulomb.Window
