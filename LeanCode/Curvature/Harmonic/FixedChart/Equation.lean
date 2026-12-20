import Curvature.Harmonic.FixedChart.Limit

/-!
# Cauchy estimate for the contracted Hessian difference

For `sc:harmonic:strong-fixed-chart`, subtract the two Ricci equations
with the first coefficient on the left. The coefficient difference
on the right multiplies only the second Hessian, whose L² size is
bounded before any convergence of second derivatives is available.
-/

open Filter MeasureTheory
open scoped ENNReal Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.FixedChart

open Extension.Ball.Density
open RicciCoordinates (Mat Q ricci)
open InteriorHessian (contract contract_bound)

variable {μ : Measure Point} {A B R S P Q' : MetricField} {T U : Point → Hess}

/-- Hölder in the two derivative slots, using one L∞ matrix and one
ordered L² Hessian. -/
theorem contraction_bound (A : MetricField) (ht : MemLp T 2 μ) :
    eLpNorm (fun x => contract (A x) (T x)) 2 μ ≤ eLpNorm A ⊤ μ * eLpNorm T 2 μ := by
  have hb (x : Point) : ‖contract (A x) (T x)‖₊ ≤ 1 * ‖A x‖₊ * ‖T x‖₊ := by
    rw [one_mul]
    exact contract_bound _ _
  simpa only [ENNReal.coe_one, one_mul] using
    eLpNorm_le_eLpNorm_top_mul_eLpNorm 2 A ht.1 contract 1 (.of_forall hb)

theorem contraction_mem (ha : MemLp A ⊤ μ) (ht : MemLp T 2 μ) :
    MemLp (fun x => contract (A x) (T x)) 2 μ := by
  refine ⟨?_,(contraction_bound A ht).trans_lt
    (ENNReal.mul_lt_top ha.2 ht.2)⟩
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
      ((RicciCoordinates.coord i j).continuous.comp_aestronglyMeasurable ha.1).smul
        ((ht.eval_piLp i).eval_piLp j).1

private theorem difference {a b r s p q : Mat 3} {t u : Hess}
    (hi : contract a t = (-2:ℝ) • r + (2:ℝ) • p)
    (hj : contract b u = (-2:ℝ) • s + (2:ℝ) • q) :
    contract a (t - u) = (-2:ℝ) • (r - s) + (2:ℝ) • (p - q) - contract (a - b) u := by
  have h₁ : contract a (t - u) = contract a t - contract a u := by
    simp only [contract, PiLp.sub_apply, smul_sub, Finset.sum_sub_distrib]
  have h₂ : contract (a - b) u = contract a u - contract b u := by
    simp only [contract, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
  rw [h₁, h₂, hi, hj, smul_sub, smul_sub]
  abel

private theorem source_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : Point → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    eLpNorm ((-2:ℝ) • f + (2:ℝ) • g - h) 2 μ ≤
      ‖(-2:ℝ)‖ₑ * eLpNorm f 2 μ + ‖(2:ℝ)‖ₑ * eLpNorm g 2 μ + eLpNorm h 2 μ := by
  have h₁ := hf.1.const_smul (-2:ℝ)
  have h₂ := hg.1.const_smul (2:ℝ)
  have hp : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have h := (eLpNorm_sub_le (h₁.add h₂) hh.1 hp).trans
    (add_le_add (eLpNorm_add_le h₁ h₂ hp) le_rfl)
  simpa only [eLpNorm_const_smul] using h

private theorem difference_estimate
    (ha : MemLp (A - B) ⊤ μ) (hu : MemLp U 2 μ)
    (hr : MemLp (R - S) 2 μ) (hp : MemLp (P - Q') 2 μ)
    (hi : ∀ᵐ x ∂μ, contract (A x) (T x) = (-2:ℝ) • R x + (2:ℝ) • P x)
    (hj : ∀ᵐ x ∂μ, contract (B x) (U x) = (-2:ℝ) • S x + (2:ℝ) • Q' x) :
    eLpNorm (fun x => contract (A x) (T x - U x)) 2 μ ≤
      ‖(-2:ℝ)‖ₑ * eLpNorm (R - S) 2 μ + ‖(2:ℝ)‖ₑ * eLpNorm (P - Q') 2 μ +
        eLpNorm (A - B) ⊤ μ * eLpNorm U 2 μ := by
  have he : (fun x => contract (A x) (T x - U x)) =ᵐ[μ]
      (-2:ℝ) • (R - S) + (2:ℝ) • (P - Q') - (fun x => contract ((A - B) x) (U x)) := by
    filter_upwards [hi,hj] with x hx hy using difference hx hy
  exact (eLpNorm_congr_ae he).trans_le ((source_bound hr hp (contraction_mem ha hu)).trans
    (add_le_add le_rfl (contraction_bound _ hu)))

/-- Contraction by the first inverse of the *difference* of the ordered
Hessians tends to zero as both indices tend to infinity. -/
theorem principal_cauchy {g : ℕ → MetricField} {a : MetricField} {c : Point} {r : ℝ}
    (hd : BoundedH₂ c r g)
    (hA : Strong (measure c r) ⊤ (fun n x => (g n x)⁻¹) a)
    (hQ : CauchyIn (measure c r) 2 (fun n x => Q (g n x)⁻¹ (fun i => D₁ (g n) x i)))
    (hR : Strong (measure c r) 2 (fun n => ricci (g n)) 0)
    (heq : ∀ n, ∀ᵐ x ∂measure c r, contract (g n x)⁻¹ (D₂ (g n) x) =
      (-2:ℝ) • ricci (g n) x + (2:ℝ) • Q (g n x)⁻¹ (fun i => D₁ (g n) x i)) :
    Tendsto (fun ij : ℕ × ℕ => eLpNorm (fun x =>
      contract (g ij.1 x)⁻¹ (D₂ (g ij.1) x - D₂ (g ij.2) x)) 2 (measure c r)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := hd.bound
  have hb' (j : ℕ) : eLpNorm (D₂ (g j)) 2 (measure c r) ≤ C := by
    apply le_trans _ (hb j)
    simp only [orderedSize, if_pos le_rfl]
    exact le_add_left le_rfl
  have ht := ENNReal.Tendsto.const_mul (a := ‖(-2:ℝ)‖ₑ)
    (hR.cauchy (by norm_num)).tendsto (.inr enorm_ne_top)
  have hs := ENNReal.Tendsto.const_mul (a := ‖(2:ℝ)‖ₑ) hQ.tendsto (.inr enorm_ne_top)
  have hu := ENNReal.Tendsto.mul_const (hA.cauchy le_top).tendsto (.inr hC.ne)
  have hl := (ht.add hs).add hu
  rw [mul_zero,mul_zero,zero_mul,add_zero,add_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le) ?_
  rintro ⟨i,j⟩
  refine (difference_estimate ((hA.mem i).sub (hA.mem j)) (hd.data j).second
    ((hR.mem i).sub (hR.mem j)) ((hQ.mem i).sub (hQ.mem j)) (heq i) (heq j)).trans ?_
  exact add_le_add le_rfl (mul_le_mul_right (hb' j) _)

end Curvature.Harmonic.FixedChart
