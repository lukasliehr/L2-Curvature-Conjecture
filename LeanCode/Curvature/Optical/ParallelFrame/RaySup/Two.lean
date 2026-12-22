import Curvature.Optical.ParallelFrame.RaySup.Basic

/-!
# Quadratic estimates for the time maximum

The first two inequalities of `st:fm096-1:ray-sup` follow by
integrating the controls for the length and the squared length.
Extended norms permit the same statements without extra finiteness
premises.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Optical.RaySup

open Sharp (X time slab xt)
open ParallelFrame (ray_continuous)

variable {s : ℝ} {f g : Field}

/-- Integrate a ray estimate, using the same time derivative bound at
every terminal time. -/
theorem power_estimate {p : ℕ} (hp : p ≠ 0) (hs : 0 < s)
    (hf : ContinuousOn f (strip s)) (hn : ∀ z ∈ strip s, 0 ≤ f z)
    (hg : ContinuousOn g (strip s))
    (h : ∀ t ∈ Icc 0 s, ∀ x, f (t,x)^p ≤ initial f x ^ p + ∫ r, g (r,x) ∂time s) :
    (∫⁻ x, maximum s f x ^ p) ≤ (∫⁻ x, ‖initial f x‖ₑ ^ p) +
      eLpNorm g 1 (slab s) := by
  have hc : Continuous (initial f) := slice hf (left_mem_Icc.mpr hs.le)
  rw [eLpNorm_one_eq_lintegral_enorm,slab,lintegral_prod_symm _ (measurable hg).enorm,
    ← lintegral_add_left (hc.measurable.enorm.pow_const _)]
  refine lintegral_mono fun x => ?_
  simp only [maximum,ENNReal.iSup_pow_of_ne_zero hp]
  refine iSup₂_le fun t ht => ?_
  rw [Real.enorm_of_nonneg (hn (t,x) ⟨ht,mem_univ _⟩),
    ← ENNReal.ofReal_pow (hn (t,x) ⟨ht,mem_univ _⟩)]
  refine (ENNReal.ofReal_le_ofReal (h t ht x)).trans (ENNReal.ofReal_add_le.trans
    (add_le_add ?_ ?_))
  · have hi : 0 ≤ initial f x := hn (0,x) ⟨left_mem_Icc.mpr hs.le,mem_univ _⟩
    rw [Real.enorm_of_nonneg hi,ENNReal.ofReal_pow hi]
  · exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
      (by rw [← Real.norm_eq_abs,ofReal_norm]; exact enorm_integral_le_lintegral_enorm _)

/-- The right hand side is the product of two bulk L² norms. -/
theorem product_one {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {a b : Y → ℝ}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) (n : ℕ) :
    eLpNorm (fun z => (n:ℝ) * a z * b z) 1 μ ≤ n * eLpNorm a 2 μ * eLpNorm b 2 μ := by
  rw [mul_assoc]
  have hh : (fun z => (n:ℝ) * a z * b z) = (n:ℝ) • (a • b) :=
    funext fun _ => mul_assoc _ _ _
  rw [hh,eLpNorm_const_smul,Real.enorm_of_nonneg (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  exact mul_le_mul_right (eLpNorm_smul_le_mul_eLpNorm hb ha) _

namespace TimeControl
variable (d : TimeControl s f g)
include d

theorem two :
    xt s 2 ⊤ f ≤ eLpNorm (initial f) 2 volume +
      (ENNReal.ofReal s)^(1/2:ℝ) * eLpNorm g 2 (slab s) := by
  let G (x : X) := ∫ t, g (t,x) ∂time s
  have hc : Continuous G := ray_continuous d.duration.le d.derivative
  have hi : Continuous (initial f) := slice d.continuous (left_mem_Icc.mpr d.duration.le)
  have he (x) : maximum s f x ≤ ‖(initial f + G) x‖ₑ := by
    refine iSup₂_le fun t ht => ?_
    rw [Real.enorm_of_nonneg (d.length (t,x) ⟨ht,mem_univ _⟩),← ofReal_norm,Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal ((d.increment ht x).trans (le_abs_self _))
  rw [xt_eq d.duration d.continuous]
  refine (eLpNorm_mono_enorm (g := initial f + G) (fun x => by
    rw [enorm_eq_self]; exact he x)).trans
    ((eLpNorm_add_le hi.aestronglyMeasurable hc.aestronglyMeasurable (by norm_num)).trans
      (add_le_add le_rfl ?_))
  rw [← Sharp.xt_two (measurable d.derivative)]
  have hre : AEStronglyMeasurable (fun x => eLpNorm (fun t => g (t,x)) 2 (time s)) volume := by
    have hg := measurable d.derivative
    have hh := Sharp.measurable_xt s (hg.stronglyMeasurable_mk) 2
    exact hh.aestronglyMeasurable.congr (Measure.ae_ae_eq_curry_of_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hg.ae_eq_mk.symm)
      |>.mono fun _ hy => eLpNorm_congr_ae hy)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ hre (.of_forall fun x => ?_)
  rw [enorm_eq_self]
  have hg : AEStronglyMeasurable (fun t => g (t,x)) (time s) :=
    (ray d.derivative _).aestronglyMeasurable measurableSet_Icc
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2) hg
  rw [eLpNorm_one_eq_lintegral_enorm,Sharp.time_mass,ENNReal.toReal_one,ENNReal.toReal_ofNat,
    show (1:ℝ)/1 - 1/2 = 1/2 by norm_num,mul_comm] at hh
  exact (enorm_integral_le_lintegral_enorm _).trans hh

theorem two_squared :
    xt s 2 ⊤ f ^ 2 ≤ eLpNorm (initial f) 2 volume ^ 2 +
      2 * eLpNorm g 2 (slab s) * eLpNorm f 2 (slab s) := by
  rw [xt_eq d.duration d.continuous,sq_norm,sq_norm]
  simp only [enorm_eq_self]
  have h : ContinuousOn (fun z => 2 * f z * g z) (strip s) :=
    (d.continuous.const_mul 2).mul d.derivative
  refine (power_estimate (p := 2) two_ne_zero d.duration d.continuous d.length h
    (fun _ ht => time_increment d.duration d.smooth h d.metric ht)).trans
      (add_le_add le_rfl ?_)
  simpa only [Nat.cast_ofNat,mul_right_comm _ (eLpNorm g 2 (slab s))] using
    product_one (measurable d.continuous) (measurable d.derivative) 2

end TimeControl
end Curvature.Optical.RaySup
