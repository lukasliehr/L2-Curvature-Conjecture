import Curvature.Fourier.TimeSlices
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Testing a path with integrable increments

For `st:a16-massive:correction`, step 2. On short subintervals
freeze one endpoint and use the scalar fundamental theorem. The
error is bounded by an arbitrary uniform modulus times the integral
of the two majorants. Additivity gives the same estimate globally
without choosing a particular sequence of partitions.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology InnerProductSpace Interval
noncomputable section

namespace Curvature.Optical.Massive.Correction.Differentiation

private theorem join {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    {A : ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 s) (hg : IntervalIntegrable g volume 0 s)
    (h : ∀ a ∈ Icc 0 s, ∀ b ∈ Icc 0 s, a ≤ b → b-a ≤ δ →
      ‖A b - A a - ∫ t in a..b, f t‖ ≤ ∫ t in a..b, g t) :
    ‖A s - A 0 - ∫ t in (0:ℝ)..s, f t‖ ≤ ∫ t in (0:ℝ)..s, g t := by
  have sub {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ s) (hab : a ≤ b) :
      uIcc a b ⊆ uIcc 0 s := by
    rw [uIcc_of_le hab,uIcc_of_le hs.le]
    exact Icc_subset_Icc ha hb
  have aux (n : ℕ) (b : ℝ) (hb : b ∈ Icc 0 s) (hn : b ≤ n * δ) :
      ‖A b - A 0 - ∫ t in (0:ℝ)..b, f t‖ ≤ ∫ t in (0:ℝ)..b, g t := by
    induction n generalizing b with
    | zero =>
      have he : b = 0 := le_antisymm (by simpa using hn) hb.1
      simp [he]
    | succ n ih =>
      let a := max 0 (b-δ)
      have ha : 0 ≤ a := le_max_left _ _
      have hab : a ≤ b := max_le hb.1 (sub_le_self _ hδ.le)
      have h₁ := sub le_rfl (hab.trans hb.2) ha
      have h₂ := sub ha hb.2 hab
      have he : b-a ≤ δ := sub_le_comm.mp (le_max_right _ _)
      have hi := ih a ⟨ha,hab.trans hb.2⟩ (max_le (by positivity)
        (by rw [Nat.cast_succ] at hn; linarith))
      have hj := h a ⟨ha,hab.trans hb.2⟩ b hb hab he
      rw [← intervalIntegral.integral_add_adjacent_intervals (hf.mono_set h₁) (hf.mono_set h₂),
        ← intervalIntegral.integral_add_adjacent_intervals (hg.mono_set h₁) (hg.mono_set h₂)]
      rw [show A b - A 0 - ((∫ t in (0:ℝ)..a, f t) + ∫ t in a..b, f t) =
        (A a - A 0 - ∫ t in (0:ℝ)..a, f t) + (A b - A a - ∫ t in a..b, f t) by abel]
      exact (norm_add_le _ _).trans (add_le_add hi hj)
  obtain ⟨n,hn⟩ := exists_nat_gt (s/δ)
  exact aux n s ⟨hs.le,le_rfl⟩ ((div_lt_iff₀ hδ).mp hn).le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : ℝ} {F v : ℝ → E} {l : ℝ → ℝ}

private theorem local_bound {a b ε : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (uIcc a b)) (hv : ContDiff ℝ 1 v)
    (hl : IntervalIntegrable l volume a b) (hp : ∀ t ∈ Icc a b, 0 ≤ l t)
    (hi : ‖F b-F a‖ ≤ ∫ t in a..b, l t)
    (hF : ∀ t ∈ Icc a b, ‖F a-F t‖ ≤ ε)
    (hw : ∀ t ∈ Icc a b, ‖v b-v t‖ ≤ ε) :
    ‖⟪v b,F b⟫_ℝ - ⟪v a,F a⟫_ℝ - ∫ t in a..b, ⟪deriv v t,F t⟫_ℝ‖ ≤
      ∫ t in a..b, ‖v t‖ * l t + ε * (l t + ‖deriv v t‖) := by
  have hd := hv.continuous_deriv le_rfl
  have ht := hd.norm.intervalIntegrable a b (μ := volume)
  have he : (∫ t in a..b, ⟪deriv v t,F a⟫_ℝ) = ⟪v b,F a⟫_ℝ - ⟪v a,F a⟫_ℝ := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
      ((hd.inner continuous_const).intervalIntegrable a b)
    intro t _
    simpa using ((hv.differentiable one_ne_zero t).hasDerivAt.inner ℝ
      (hasDerivAt_const t (F a)))
  have he' : (∫ t in a..b, ⟪deriv v t,F a - F t⟫_ℝ) =
      (⟪v b,F a⟫_ℝ - ⟪v a,F a⟫_ℝ) - ∫ t in a..b, ⟪deriv v t,F t⟫_ℝ := by
    simp only [inner_sub_right]
    rw [intervalIntegral.integral_sub ((hd.inner continuous_const).intervalIntegrable a b)
      ((hd.continuousOn.inner hc).intervalIntegrable),he]
  have h₀ : ‖∫ t in a..b, ⟪deriv v t,F a-F t⟫_ℝ‖ ≤ ∫ t in a..b, ε*‖deriv v t‖ := by
    apply intervalIntegral.norm_integral_le_of_norm_le hab _ (ht.const_mul _)
    exact .of_forall fun t ht => (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (hF t (Ioc_subset_Icc_self ht))
        (norm_nonneg _)).trans_eq (mul_comm _ _))
  have h₁ := (norm_inner_le_norm (𝕜 := ℝ) (v b) (F b-F a)).trans
    (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
  rw [← intervalIntegral.integral_const_mul] at h₁
  have h₂ := (norm_add_le _ _).trans (add_le_add h₁ h₀)
  rw [inner_sub_right,he',← intervalIntegral.integral_add (hl.const_mul _) (ht.const_mul _)] at h₂
  rw [show ⟪v b,F b⟫_ℝ - ⟪v a,F a⟫_ℝ - (∫ t in a..b, ⟪deriv v t,F t⟫_ℝ) =
    (⟪v b,F b⟫_ℝ - ⟪v b,F a⟫_ℝ) + ((⟪v b,F a⟫_ℝ - ⟪v a,F a⟫_ℝ) -
      ∫ t in a..b, ⟪deriv v t,F t⟫_ℝ) by abel]
  refine h₂.trans (intervalIntegral.integral_mono_on hab
    ((hl.const_mul _).add (ht.const_mul _))
    ((hl.continuousOn_mul hv.continuous.norm.continuousOn).add ((hl.add ht).const_mul _)) ?_)
  intro t ht
  have hn := (norm_sub_norm_le (v b) (v t)).trans (hw t ht)
  nlinarith only [mul_le_mul_of_nonneg_right hn (hp t ht)]

theorem test_bound (hs : 0 < s) (hc : ContinuousOn F (Icc 0 s)) (hv : ContDiff ℝ 1 v)
    (hv₀ : v 0 = 0) (hvs : v s = 0)
    (hl : IntervalIntegrable l volume 0 s) (hp : ∀ t ∈ Icc 0 s, 0 ≤ l t)
    (hi : ∀ a ∈ Icc 0 s, ∀ b ∈ Icc 0 s, a ≤ b → ‖F b-F a‖ ≤ ∫ t in a..b, l t) :
    ‖∫ t in (0:ℝ)..s, ⟪deriv v t,F t⟫_ℝ‖ ≤ ∫ t in (0:ℝ)..s, ‖v t‖ * l t := by
  have hd := hv.continuous_deriv le_rfl
  have h' : ContinuousOn F (uIcc 0 s) := by rw [uIcc_of_le hs.le]; exact hc
  have hf := (hd.continuousOn.inner h' (𝕜 := ℝ)).intervalIntegrable (μ := volume)
  have hg := hl.continuousOn_mul hv.continuous.norm.continuousOn
  have hr := hl.add (hd.norm.intervalIntegrable 0 s)
  have hb (ε : ℝ) (hε : 0 < ε) :
      ‖∫ t in (0:ℝ)..s, ⟪deriv v t,F t⟫_ℝ‖ ≤ (∫ t in (0:ℝ)..s, ‖v t‖*l t) +
        ε * (∫ t in (0:ℝ)..s, l t + ‖deriv v t‖) := by
    obtain ⟨δ,hδ,hb⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (hc.prodMk hv.continuous.continuousOn)) ε hε
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add hg (hr.const_mul ε)]
    have hh := join hs (half_pos hδ) (A := fun x => ⟪v x,F x⟫_ℝ) hf
      (hg.add (hr.const_mul ε)) (fun a ha b hb' hab he => by
        have hsub := Icc_subset_Icc ha.1 hb'.2
        have hu : uIcc a b ⊆ Icc 0 s := by rw [uIcc_of_le hab]; exact hsub
        have hl' := hl.mono_set (show uIcc a b ⊆ uIcc 0 s from by rw [uIcc_of_le hs.le]; exact hu)
        refine local_bound hab (hc.mono hu) hv hl' (fun t ht => hp t (hsub ht))
          (hi a ha b hb' hab) ?_ ?_
        · intro t ht
          have hd' : dist a t < δ := by rw [Real.dist_eq,abs_of_nonpos (by linarith [ht.1] : a - t ≤ 0)]; linarith [ht.2]
          rw [← dist_eq_norm]
          have hs' := hb a ha t (hsub ht) hd'
          rw [Prod.dist_eq] at hs'
          exact (max_lt_iff.mp hs').1.le
        · intro t ht
          have hd' : dist b t < δ := by rw [Real.dist_eq,abs_of_nonneg (by linarith [ht.2] : 0 ≤ b - t)]; linarith [ht.1]
          rw [← dist_eq_norm]
          have hs' := hb b hb' t (hsub ht) hd'
          rw [Prod.dist_eq] at hs'
          exact (max_lt_iff.mp hs').2.le)
    simpa only [hv₀,hvs,inner_zero_left,sub_zero,zero_sub,norm_neg] using hh
  have hh : Continuous (fun t : ℝ => (∫ x in (0:ℝ)..s, ‖v x‖ * l x) +
      t * (∫ x in (0:ℝ)..s, l x + ‖deriv v x‖)) :=
    continuous_const.add (continuous_id.mul continuous_const)
  simpa only [zero_mul,add_zero] using ge_of_tendsto
    (hh.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    (eventually_mem_nhdsWithin.mono hb)

end Curvature.Optical.Massive.Correction.Differentiation
