import Curvature.Harmonic.Transition.Absorption.Scalar

/-!
# Absorbing the nonlinear error across all localized derivatives

In `st:fd019-2:atlas`, Step 3, first sum the scalar estimates so
that every component of the coupled error appears with a fixed common
coefficient. Young's inequality then uses half of the sum of all the
ordered Hessian norms, with no division by a gradient norm.
-/

open Filter MeasureTheory Set Finset
open scoped ENNReal Real Topology Matrix.Norms.Frobenius ContDiff
noncomputable section

namespace Curvature.Harmonic.Transition.Absorption
open FixedChart (MetricField Strong)
open RicciCoordinates (part)
open Sobolev Extension.Ball.Density

variable {V : Set X} {f : Scalar} {w : ℕ → Scalar} {ι : Type*} [Fintype ι]

theorem gradient_limit (hl : Small V 1 w) :
    Tendsto (fun n => gradSize V (w n)) atTop (𝓝 0) := by
  have he (i : Fin 3) : Strong (volume.restrict V) 2 (fun n x => D₁ (w n) x i) 0 :=
    hl [i] le_rfl
  have ht : Tendsto (fun n => eLpNorm (D₁ (w n)) 2 (volume.restrict V)) atTop (𝓝 0) := by
    refine tendsto_gradient_of_entries (by norm_num) (fun n i => ((he i).mem n).1) (fun i => ?_)
    simpa only [sub_zero] using (he i).tendsto
  simpa only [gradSize, Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

theorem small_two (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hk : ∀ n, HasCompactSupport (w n))
    (hl : Small V 1 w) (ht : Tendsto (fun n => hessSize V (w n)) atTop (𝓝 0)) :
    Small V 2 w := by
  have hm (n) : MemLp (D₂ (w n)) 2 (volume.restrict V) :=
    (D₂_continuous (hw n)).memLp_of_hasCompactSupport (D₂_compact (hk n))
  have hh : Strong (volume.restrict V) 2 (fun n => D₂ (w n)) 0 := by
    refine ⟨hm,MemLp.zero,?_⟩
    simp only [sub_zero]
    exact (ENNReal.tendsto_toReal_zero_iff fun n => (hm n).2.ne).mp ht
  intro l h
  match l with
  | [] => exact hl [] (by simp)
  | [i] => exact hl [i] le_rfl
  | [i,j] =>
    change Strong _ _ (fun n => part i (part j (w n))) 0
    simp_rw [part_part (hw _)]
    exact ⟨fun n => ((hm n).eval_piLp i).eval_piLp j,MemLp.zero,
      tendsto_entry (tendsto_entry hh.tendsto i) j⟩
  | _::_::_::_ => simp at h

theorem uniform_limit (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hk : ∀ n, HasCompactSupport (w n))
    (hs : ∀ n, tsupport (w n) ⊆ V) (hl : Small V 1 w)
    (ht : Tendsto (fun n => hessSize V (w n)) atTop (𝓝 0)) :
    TendstoUniformlyOn w 0 atTop V := by
  have hu := ((gradient_limit hl).sqrt.const_mul Elliptic.C_X).mul ht.sqrt
  rw [Real.sqrt_zero, mul_zero] at hu
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hu.eventually (gt_mem_nhds hε)] with n hn
  intro x _
  rw [Pi.zero_apply, dist_zero_left]
  exact (pointwise (hw n) (hk n) (hs n) x).trans_lt hn

private theorem young (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hs : tsupport f ⊆ V) {K : ℝ} (hK : 0 ≤ K) :
    K * cost V f ≤ hessSize V f / 2 + (K * factor)^2 * gradSize V f / 2 := by
  refine (mul_le_mul_of_nonneg_left (cost_bound hf hk hs) hK).trans ?_
  have h := sq_nonneg (√(hessSize V f) - K * factor * √(gradSize V f))
  rw [sub_sq, mul_pow (K * factor), Real.sq_sqrt (show 0 ≤ hessSize V f from
    ENNReal.toReal_nonneg), Real.sq_sqrt (show 0 ≤ gradSize V f from ENNReal.toReal_nonneg)] at h
  linarith

/-- All component constants are summed before applying the scalar
inequality to the nonlinear factors. The index type can be empty. -/
theorem sum_bound {u : ι → Scalar} {C b : ι → ℝ}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hk : ∀ i, HasCompactSupport (u i))
    (hs : ∀ i, tsupport (u i) ⊆ V)
    (hp : ∀ i, hessSize V (u i) ≤ 2 * (b i + C i * ∑ j, cost V (u j))) :
    ∑ i, hessSize V (u i) ≤ 4 * (∑ i, b i) +
      (2 * (∑ i, |C i|) * factor)^2 * ∑ i, gradSize V (u i) := by
  let K := 2 * ∑ i, |C i|
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)
  have hc : 0 ≤ ∑ j, cost V (u j) := sum_nonneg fun _ _ => cost_nonneg _ _
  have hx : ∑ i, hessSize V (u i) ≤ 2 * (∑ i, b i) + K * ∑ j, cost V (u j) := by
    have h := sum_le_sum (s := univ) (fun i _ => (hp i).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (le_abs_self (C i)) hc)) (by norm_num : (0:ℝ) ≤ 2)))
    rwa [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, mul_add, ← mul_assoc] at h
  have hy := sum_le_sum (s := univ) (fun i _ => young (hu i) (hk i) (hs i) hK)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
    ← Finset.mul_sum] at hy
  change _ ≤ 4 * (∑ i, b i) + (K * factor)^2 * ∑ i, gradSize V (u i)
  linarith

theorem hessian_limit {u : ι → ℕ → Scalar}
    (hu : ∀ i n, ContDiff ℝ ∞ (u i n)) (hk : ∀ i n, HasCompactSupport (u i n))
    (hs : ∀ i n, tsupport (u i n) ⊆ V) (hl : ∀ i, Small V 1 (u i))
    (hp : ∀ i, ∃ (C : ℝ) (b : ℕ → ℝ), Tendsto b atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, hessSize V (u i n) ≤ 2 * (b n + C * ∑ j, cost V (u j n))) :
    ∀ i, Tendsto (fun n => hessSize V (u i n)) atTop (𝓝 0) := by
  choose C b hb ht using hp
  have hx := tendsto_finsetSum (a := fun _ => (0:ℝ)) univ (fun i _ => hb i)
  have hy := tendsto_finsetSum (a := fun _ => (0:ℝ)) univ (fun i _ => gradient_limit (hl i))
  have hz := (hx.const_mul 4).add (hy.const_mul ((2 * (∑ i, |C i|) * factor)^2))
  simp only [sum_const_zero,mul_zero,add_zero] at hz
  intro i
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (.of_forall fun _ => ENNReal.toReal_nonneg)
  filter_upwards [eventually_all.mpr ht] with n hn
  refine (single_le_sum (f := fun j => hessSize V (u j n))
    (fun _ _ => ENNReal.toReal_nonneg) (mem_univ i)).trans ?_
  exact sum_bound (u := fun j => u j n) (C := C) (b := fun j => b j n)
    (fun j => hu j n) (fun j => hk j n) (fun j => hs j n) hn

end Curvature.Harmonic.Transition.Absorption
