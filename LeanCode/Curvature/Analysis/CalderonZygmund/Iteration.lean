import Curvature.Analysis.CalderonZygmund.Setting.Hessian
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Mixed L² and Lᵖ iteration for the frozen Hessian

Last step of `st:cz-b:cutoff-step`. Start in the intersection, contract
the error in L², and use the uniform Lᵖ bound along an a.e. convergent
subsequence. Only the L² identity for the solution is required.
-/

open Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Elliptic.CZ

/-- Uniform Lᵖ control of iterates passes to the given L² solution.
The Fatou argument also works at the limiting exponents. -/
theorem iteration {p M : ℝ≥0∞} (_hp : 1 ≤ p) (_hpt : p < ⊤) (hM : M < ⊤)
    {z : X → Hessian} (hz : MemLp z 2 volume)
    (step : (X → Hessian) → X → Hessian)
    (hs : ∀ y, MemLp y 2 volume → MemLp y p volume →
      MemLp (step y) 2 volume ∧ MemLp (step y) p volume ∧
      eLpNorm (z - step y) 2 volume ≤ (1/2:ℝ≥0∞) * eLpNorm (z-y) 2 volume ∧
      eLpNorm (step y) p volume ≤ M + (1/2:ℝ≥0∞) * eLpNorm y p volume) :
    MemLp z p volume ∧ eLpNorm z p volume ≤ 2*M := by
  let u (n : ℕ) := step^[n] 0
  have hu (n : ℕ) : MemLp (u n) 2 volume ∧ MemLp (u n) p volume ∧
      eLpNorm (z - u n) 2 volume ≤ (1/2:ℝ≥0∞) ^ n * eLpNorm z 2 volume ∧
      eLpNorm (u n) p volume ≤ 2*M := by
    induction n with
    | zero =>
      change MemLp (0 : X → Hessian) 2 volume ∧ _
      exact ⟨MemLp.zero,MemLp.zero,by simp [u],by simp [u]⟩
    | succ n ih =>
      rw [show u (n+1) = step (u n) from Function.iterate_succ_apply' ..]
      obtain ⟨h₂,hp,he,hb⟩ := hs (u n) ih.1 ih.2.1
      refine ⟨h₂,hp,he.trans ?_,hb.trans ?_⟩
      · rw [pow_succ',mul_assoc]
        exact mul_le_mul_right ih.2.2.1 _
      · calc
          _ ≤ M + (1/2:ℝ≥0∞) * (2*M) := by gcongr; exact ih.2.2.2
          _ = 2*M := by
            rw [one_div,← mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by simp),one_mul,two_mul]
  have ht : Tendsto (fun n => (1/2:ℝ≥0∞)^n * eLpNorm z 2 volume) atTop (𝓝 0) := by
    have hc : (1/2:ℝ≥0∞) < 1 := by rw [one_div]; exact ENNReal.one_half_lt_one
    simpa only [zero_mul] using
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc) (.inr hz.2.ne)
  have hc : TendstoInMeasure volume u atTop z :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) (fun n => (hu n).1.1) hz.1
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
        (fun n => by rw [eLpNorm_sub_comm]; exact (hu n).2.2.1))
  obtain ⟨k,_,hk⟩ := hc.exists_seq_tendsto_ae
  have h := Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := u ∘ k)
    (.of_forall fun n => (hu (k n)).2.2.2) (fun n => (hu (k n)).1.1) hk
  exact ⟨⟨hz.1,h.trans_lt (ENNReal.mul_lt_top (by norm_num) hM)⟩,h⟩

/-- The same array operator acts on each mixed iterate in both norms.
`B` is the pointwise contraction with the coefficient error. -/
theorem absorb_operator {p M₂ M ε : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p < ⊤) (hm : M < ⊤)
    (h₂ : M₂ * ε ≤ 1/2) (hs : M * ε ≤ 1/2)
    (T : (X → ℂ) → X → Hessian) (B : (X → Hessian) → X → ℂ)
    (Tsub : ∀ f g, MemLp f 2 volume → MemLp g 2 volume → T (f-g) =ᵐ[volume] T f - T g)
    (T₂ : ∀ f, MemLp f 2 volume → MemLp (T f) 2 volume ∧
      eLpNorm (T f) 2 volume ≤ M₂ * eLpNorm f 2 volume)
    (Tp : ∀ f, MemLp f 2 volume → MemLp f p volume → MemLp (T f) p volume ∧
      eLpNorm (T f) p volume ≤ M * eLpNorm f p volume)
    (Bsub : ∀ u v, B (u-v) = B u - B v)
    (Bbound : ∀ (q : ℝ≥0∞) u, MemLp u q volume → MemLp (B u) q volume ∧
      eLpNorm (B u) q volume ≤ ε * eLpNorm u q volume)
    {z : X → Hessian} {h : X → ℂ} {Q : X → Hessian}
    (hz : MemLp z 2 volume) (hh₂ : MemLp h 2 volume) (hhp : MemLp h p volume)
    (hQ₂ : MemLp Q 2 volume) (hQp : MemLp Q p volume)
    (he : z =ᵐ[volume] T (h-B z) + Q) :
    MemLp z p volume ∧ eLpNorm z p volume ≤ 2 * (M * eLpNorm h p volume + eLpNorm Q p volume) := by
  refine iteration hp hpt (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hm hhp.2,hQp.2⟩)
    hz (fun y => T (h-B y) + Q) ?_
  intro y hy₂ hyp
  have hz₂ := hh₂.sub (Bbound 2 z hz).1
  have hf₂ := hh₂.sub (Bbound 2 y hy₂).1
  obtain ⟨hby,hy⟩ := Bbound p y hyp
  obtain ⟨ht,ht'⟩ := Tp _ hf₂ (hhp.sub hby)
  refine ⟨(T₂ _ hf₂).1.add hQ₂,ht.add hQp,?_,?_⟩
  · have hb : B (y-z) = h-B z - (h-B y) := by rw [Bsub]; abel
    have hdiff : z - (T (h-B y) + Q) =ᵐ[volume] T (B (y-z)) := by
      rw [hb]
      filter_upwards [he,Tsub _ _ hz₂ hf₂] with x hx hx'
      simp only [Pi.sub_apply,hx,hx',Pi.add_apply,add_sub_add_right_eq_sub]
    rw [eLpNorm_congr_ae hdiff]
    obtain ⟨hd,hb'⟩ := Bbound 2 _ (hy₂.sub hz)
    calc
      _ ≤ M₂ * eLpNorm (B (y-z)) 2 volume := (T₂ _ hd).2
      _ ≤ M₂ * (ε * eLpNorm (y-z) 2 volume) := mul_le_mul_right hb' _
      _ ≤ _ := by
        rw [← mul_assoc,eLpNorm_sub_comm]
        exact mul_le_mul_left h₂ _
  · calc
      _ ≤ eLpNorm (T (h-B y)) p volume + eLpNorm Q p volume := eLpNorm_add_le ht.1 hQp.1 hp
      _ ≤ M * (eLpNorm h p volume + ε * eLpNorm y p volume) + eLpNorm Q p volume := by
        gcongr
        exact ht'.trans (mul_le_mul_right ((eLpNorm_sub_le hhp.1 hby.1 hp).trans
          (add_le_add_right hy _)) _)
      _ ≤ _ := by
        rw [mul_add,← mul_assoc,add_right_comm]
        exact add_le_add_right (mul_le_mul_left hs _) _

end Curvature.Elliptic.CZ
