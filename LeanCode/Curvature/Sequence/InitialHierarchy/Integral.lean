import Curvature.Parabolic.Background.Bochner
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Passing the adjacent estimate through exhaustion

For `st:remainder-flux:initial-hierarchy` isolate the scalar
comparison from the tensor calculation. The three L² norms use the
same Borel measure. Neither volume finiteness nor a positive lower
bound on the two endpoint norms is required.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Sequence.InitialHierarchy

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g h : X → ℝ}

private theorem l2_real (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal = √(∫ x, f x ^ 2 ∂μ) := by
  rw [toReal_eLpNorm hf.1,lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.1]
  simp [Real.sqrt_eq_rpow]

private theorem product_integral (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ‖f x‖ * ‖g x‖) μ ∧
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  rw [l2_real hf,l2_real hg]
  simpa only [Real.norm_eq_abs,sq_abs] using Parabolic.integral_cauchy_schwarz hf hg

private theorem tested (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    {χ D J : X → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hi : Integrable (fun x => χ x * g x ^ 2) μ)
    (hd : Integrable D μ) (hj : Integrable J μ)
    (he : (∫ x, D x ∂μ) = -∫ x, J x ∂μ)
    (hdiv : ∀ x, χ x * g x ^ 2 ≤ D x + √3 * (‖f x‖ * ‖h x‖))
    (herr : ∀ x, -J x ≤ a * (‖f x‖ * ‖g x‖)) :
    (∫ x, χ x * g x ^ 2 ∂μ) ≤
      √3 * (eLpNorm f 2 μ).toReal * (eLpNorm h 2 μ).toReal +
      a * (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  obtain ⟨hu,hu'⟩ := product_integral hf hh
  obtain ⟨hv,hv'⟩ := product_integral hf hg
  have h₁ := integral_mono hi (hd.add (hu.const_mul √3)) hdiv
  have h₂ := integral_mono hj.neg (hv.const_mul a) herr
  rw [integral_add' hd (hu.const_mul _),integral_const_mul,he] at h₁
  simp only [Pi.neg_apply,integral_neg,integral_const_mul] at h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hu' (Real.sqrt_nonneg 3),
    mul_le_mul_of_nonneg_left hv' ha]

theorem exhaustion (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (χ D J : ℕ → X → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (χ n) μ)
    (hb : ∀ n x, χ n x ∈ Icc (0:ℝ) 1) (ht : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (hp : ∀ n, Integrable (D n) μ ∧ Integrable (J n) μ ∧
      (∫ x, D n x ∂μ) = -∫ x, J n x ∂μ)
    (hdiv : ∀ n x, χ n x * g x ^ 2 ≤ D n x + √3 * (‖f x‖ * ‖h x‖))
    (herr : ∀ n x, -J n x ≤ (3/(n+1:ℝ)) * (‖f x‖ * ‖g x‖)) :
    (eLpNorm g 2 μ).toReal ^ 2 ≤
      √3 * (eLpNorm f 2 μ).toReal * (eLpNorm h 2 μ).toReal := by
  let A (n : ℕ) (x : X) := χ n x * g x ^ 2
  have hm' (n) : AEStronglyMeasurable (A n) μ := (hm n).mul hg.integrable_sq.1
  have hle (n) : ∀ᵐ x ∂μ, ‖A n x‖ ≤ g x ^ 2 := by
    refine .of_forall fun x => ?_
    unfold A
    rw [Real.norm_of_nonneg (mul_nonneg (hb n x).1 (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (hb n x).2
  have ht' : Tendsto (fun n => ∫ x, A n x ∂μ) atTop (𝓝 ((eLpNorm g 2 μ).toReal ^ 2)) := by
    rw [l2_real hg,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
    exact tendsto_integral_of_dominated_convergence _ hm' hg.integrable_sq hle
      (.of_forall fun x => by simpa [A] using (ht x).mul_const (g x ^ 2))
  have hs : Tendsto (fun n : ℕ => 3/(n+1:ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat (3:ℝ))
  have hr := (hs.mul_const (eLpNorm f 2 μ).toReal).mul_const (eLpNorm g 2 μ).toReal
  have hu := hr.const_add (√3 * (eLpNorm f 2 μ).toReal * (eLpNorm h 2 μ).toReal)
  simp only [zero_mul,add_zero] at hu
  refine le_of_tendsto_of_tendsto' ht' hu fun n => ?_
  exact tested hf hg hh (by positivity : 0 ≤ 3/(n+1:ℝ))
    (hg.integrable_sq.mono' (hm' n) (hle n)) (hp n).1 (hp n).2.1 (hp n).2.2 (hdiv n) (herr n)

end Curvature.Sequence.InitialHierarchy
