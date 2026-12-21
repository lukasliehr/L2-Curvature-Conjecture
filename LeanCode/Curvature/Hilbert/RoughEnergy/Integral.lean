import Curvature.Hilbert.Pairings
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Localized tests and removal of the cutoffs

The scalar estimates in `st:fd006-1:rough-energy` use the two
given L² fields. The derivative is assumed square integrable only
after multiplication by a cutoff. Fatou supplies the global bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Hilbert.RoughEnergy
variable {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {f v b : M → ℝ}

private theorem product (hv : MemLp v 2 μ) (hf : MemLp f 2 μ) :
    Integrable (fun x => v x * f x) μ ∧
    (∫ x, v x * f x ∂μ) ≤ (eLpNorm v 2 μ).toReal * (eLpNorm f 2 μ).toReal := by
  obtain ⟨w,_,hi,ha,hb,hc⟩ := scalar_pairing
    (by simpa using ENNReal.HolderTriple.inv_add_inv_eq_inv 2 2 1)
    hv.coeFn_toLp.symm hf.coeFn_toLp.symm
  refine ⟨hi,(le_abs_self _).trans (ha.trans (hb.trans_le (hc.trans_eq ?_)))⟩
  rw [Lp.norm_toLp,Lp.norm_toLp]

theorem test {D J u : M → ℝ} {a : ℝ} (hv : MemLp v 2 μ) (hf : MemLp f 2 μ)
    (hi : Integrable u μ) (hd : Integrable D μ) (hj : Integrable J μ)
    (he : (∫ x, D x ∂μ) = -∫ x, J x ∂μ)
    (h : ∀ x, u x ≤ 2 * (D x + J x) + 2 * (v x * f x) + (4*a^2) * (f x * f x)) :
    (∫ x, u x ∂μ) ≤ 2 * (eLpNorm v 2 μ).toReal * (eLpNorm f 2 μ).toReal +
      4*a^2 * (eLpNorm f 2 μ).toReal ^ 2 := by
  obtain ⟨hp,hp'⟩ := product hv hf
  obtain ⟨hq,hq'⟩ := product hf hf
  have hz : (∫ x, D x + J x ∂μ) = 0 := by rw [integral_add hd hj,he,neg_add_cancel]
  have hs : Integrable (fun x => D x + J x) μ := hd.add hj
  have hl := integral_mono hi (((hs.const_mul 2).add (hp.const_mul 2)).add
    (hq.const_mul (4*a^2))) h
  rw [integral_add' ((hs.const_mul 2).add (hp.const_mul 2)) (hq.const_mul _),
    integral_add' (hs.const_mul 2) (hp.const_mul 2),integral_const_mul,
    integral_const_mul,integral_const_mul,hz,mul_zero,zero_add] at hl
  rw [mul_assoc (2:ℝ),sq ((eLpNorm f 2 μ).toReal)]
  exact hl.trans (add_le_add (mul_le_mul_of_nonneg_left hp' (by norm_num))
    (mul_le_mul_of_nonneg_left hq' (by positivity)))

theorem fatou {u : ℕ → M → ℝ} {C : ℝ} {B : ℕ → ℝ}
    (hu : ∀ n, Measurable (u n)) (hi : ∀ n, Integrable (u n) μ)
    (hp : ∀ n x, 0 ≤ u n x) (hb : ∀ n, (∫ x, u n x ∂μ) ≤ B n)
    (hc : Tendsto B atTop (𝓝 C)) (ht : ∀ x, ∀ᶠ n in atTop, u n x = b x ^ 2) :
    (∫⁻ x, ENNReal.ofReal (b x ^ 2) ∂μ) ≤ ENNReal.ofReal C := by
  let U (n : ℕ) (x : M) := ENNReal.ofReal (u n x)
  have he (x : M) : ENNReal.ofReal (b x ^ 2) = liminf (fun n => U n x) atTop := by
    have hh : Tendsto (fun n => U n x) atTop (𝓝 (ENNReal.ofReal (b x ^ 2))) :=
      tendsto_const_nhds.congr' ((ht x).mono fun n hn => congrArg ENNReal.ofReal hn.symm)
    exact hh.liminf_eq.symm
  simp_rw [he]
  refine (lintegral_liminf_le (u := atTop) (f := U)
    (fun n => ENNReal.measurable_ofReal.comp (hu n))).trans ?_
  have hB : Tendsto (fun n => ENNReal.ofReal (B n)) atTop (𝓝 (ENNReal.ofReal C)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc
  refine le_trans (liminf_le_liminf ?_) hB.liminf_eq.le
  refine Eventually.of_forall fun n => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (hp n))]
  exact ENNReal.ofReal_le_ofReal (hb n)

end Curvature.Hilbert.RoughEnergy
