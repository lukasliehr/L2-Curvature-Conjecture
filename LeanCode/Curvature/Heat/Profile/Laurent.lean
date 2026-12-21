import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Laurent moments of a smooth compactly supported profile

Lemma 22.21 (`st:heat-b:profile-existence`). Work with the smooth
zero extension on the real line. All negative powers in the
integration by parts argument are evaluated on [1,2].
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Heat

def moment (j : ℤ) (f : ℝ → ℝ) := ∫ x in Ioi (0:ℝ), x^j * f x

/-- All the specified moments and the support of the single profile. -/
structure Moments (N : ℕ) (n : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ n
  compact : HasCompactSupport n
  support : tsupport n ⊆ Ioo 1 2
  total : (∫ x in Ioi (0:ℝ), n x) = 1
  vanishes : ∀ j : ℤ, j ≠ 0 → |j| ≤ N → moment j n = 0

namespace Laurent

def window := Icc (5/4:ℝ) (7/4:ℝ)

theorem inside : window ⊆ Ioo (1:ℝ) 2 := by
  rintro x ⟨hl,hu⟩
  exact ⟨by linarith, by linarith⟩

structure Test (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  support : tsupport f ⊆ window

variable {f : ℝ → ℝ}

theorem Test.zero (h : Test f) {x : ℝ} (hx : x ∉ Ioo (1:ℝ) 2) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hm => hx (inside (h.support hm)))

theorem Test.interval (h : Test f) (j : ℤ) :
    moment j f = ∫ x in (1:ℝ)..2, x^j * f x := by
  have he {A : Set ℝ} (hA : Ioo (1:ℝ) 2 ⊆ A) :
      (∫ x in A, x^j * f x) = ∫ x, x^j * f x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [h.zero (fun h => hx (hA h)),mul_zero]
  rw [moment,intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),
    he (A := Ioi 0) (fun x hx => lt_trans (by norm_num) hx.1),he Ioo_subset_Ioc_self]

def weighted (f : ℝ → ℝ) (x : ℝ) := x * f x

theorem Test.weighted (h : Test f) : Test (Laurent.weighted f) :=
  ⟨contDiff_id.mul h.smooth,(tsupport_mul_subset_right (f := id) (g := f)).trans h.support⟩

theorem Test.derivative (h : Test f) : Test (deriv f) :=
  ⟨(contDiff_infty_iff_deriv.mp h.smooth).2,tsupport_deriv_subset.trans h.support⟩

theorem continuous_power (j : ℤ) : ContinuousOn (fun x : ℝ => x^j) (Icc 1 2) :=
  fun x hx => (hasDerivAt_zpow j x (.inl (by linarith [hx.1]))).continuousAt.continuousWithinAt

theorem Test.integrable (h : Test f) (j : ℤ) :
    IntervalIntegrable (fun x => x^j * f x) volume 1 2 :=
  ((continuous_power j).mul h.smooth.continuous.continuousOn).intervalIntegrable_of_Icc
    (by norm_num)

theorem Test.by_parts (h : Test f) (j : ℤ) :
    moment j (deriv (Laurent.weighted f)) = -(j : ℝ) * moment j f := by
  have h₁ := h.weighted.zero (x := 1) (by simp)
  have h₂ := h.weighted.zero (x := 2) (by simp)
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 1) (b := 2) (u := fun x => x^j) (u' := fun x => (j:ℝ) * x^(j-1))
    (v := Laurent.weighted f) (v' := deriv (Laurent.weighted f))
    (by rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]; exact continuous_power j)
    h.weighted.smooth.continuous.continuousOn
    (fun x hx => hasDerivAt_zpow j x (.inl (by
      norm_num [mem_Ioo] at hx
      linarith [hx.1])))
    (fun x _ => (h.weighted.smooth.differentiable (by simp) x).hasDerivAt)
    ((continuousOn_const.mul (continuous_power (j-1))).intervalIntegrable_of_Icc
      (by norm_num))
    (h.weighted.derivative.smooth.continuous.intervalIntegrable _ _)
  rw [h.weighted.derivative.interval,h.interval,hp,h₁,h₂,mul_zero,mul_zero,sub_zero,
    zero_sub,neg_mul,← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
  intro x hx
  have he : x^(j-1) * x = x^j := by
    rw [← zpow_add_one₀ (by linarith [hx.1] : x ≠ 0),sub_add_cancel]
  dsimp only [Laurent.weighted]
  rw [mul_assoc,← mul_assoc (x^(j-1)),he]

def kill (k : ℤ) (f : ℝ → ℝ) (x : ℝ) :=
  f x + (k:ℝ)⁻¹ * deriv (weighted f) x

theorem Test.kill (h : Test f) (k : ℤ) : Test (Laurent.kill k f) := by
  refine ⟨h.smooth.add (contDiff_const.mul h.weighted.derivative.smooth),?_⟩
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra hn
  have hf : f x = 0 := image_eq_zero_of_notMem_tsupport (fun a => hn (h.support a))
  have hd : deriv (Laurent.weighted f) x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun a => hn (h.weighted.derivative.support a))
  exact hx (by simp [Laurent.kill,hf,hd])

theorem Test.step (h : Test f) (j k : ℤ) :
    moment j (Laurent.kill k f) = (1 - (j:ℝ) / k) * moment j f := by
  have hi := h.weighted.derivative.integrable j
  have hh : moment j (Laurent.kill k f) =
      moment j f + (k:ℝ)⁻¹ * moment j (deriv (Laurent.weighted f)) := by
    rw [(h.kill k).interval,h.interval,h.weighted.derivative.interval,
      ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
        (h.integrable j) (hi.const_mul _)]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [Laurent.kill]
    ring
  rw [hh,h.by_parts]
  ring

end Laurent
end Curvature.Heat
