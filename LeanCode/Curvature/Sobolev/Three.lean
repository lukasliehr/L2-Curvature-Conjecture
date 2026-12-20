import Curvature.Sobolev.ThreeApproximation

/-!
# The Euclidean homogeneous Sobolev inequality

Part (c) of `sc:fourier:sobolev-three`. Fatou's lemma first gives the
bound for the limiting field. Applying it once more to differences with
a fixed smooth approximant gives convergence in L⁶ of the same sequence.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Real Topology ContDiff

namespace Curvature.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Domain 3 → E} {G : Domain 3 → Gradient 3 E}

/-- The homogeneous inequality is closed under almost everywhere convergence
of smooth approximants and strong L² convergence of the gradient tuple. -/
theorem sobolev_three_of_limit {v : ℕ → Domain 3 → E}
    (hk : ∀ n, HasCompactSupport (v n)) (hc : ∀ n, ContDiff ℝ ∞ (v n))
    (hf : ∀ᵐ x ∂volume, Tendsto (fun n ↦ v n x) atTop (𝓝 (f x)))
    (hg : MemLp G 2)
    (ht : Tendsto (fun n ↦ eLpNorm (classicalGradient (v n) - G) 2 volume) atTop (𝓝 0)) :
    MemLp f 6 ∧ eLpNorm f 6 volume ≤ ENNReal.ofReal S₃ * eLpNorm G 2 volume := by
  have hm (n) := (hc n).continuous.aestronglyMeasurable (μ := volume)
  have he : eLpNorm f 6 volume ≤ ENNReal.ofReal S₃ * eLpNorm G 2 volume := by
    have ha := ht.add (tendsto_const_nhds (x := eLpNorm G 2 volume))
    rw [zero_add] at ha
    have hb := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal S₃) ha
      (Or.inr ENNReal.ofReal_ne_top)
    apply (Lp.eLpNorm_lim_le_liminf_eLpNorm hm f hf).trans
    apply le_trans _ hb.liminf_eq.le
    refine liminf_le_liminf ?_
    filter_upwards with n
    have hd : ContDiff ℝ 1 (v n) := (hc n).of_le (by simp)
    have hD := classicalGradient_memLp hd (hk n) 2
    have h := eLpNorm_add_le (hD.1.sub hg.1) hg.1 (by norm_num : 1 ≤ (2 : ℝ≥0∞))
    rw [sub_add_cancel] at h
    exact (sobolev_three_smooth hd (hk n)).trans (mul_le_mul_right h _)
  exact ⟨⟨aestronglyMeasurable_of_tendsto_ae atTop hm hf,
    he.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.2)⟩,he⟩

theorem classicalGradient_sub {v w : Domain 3 → E} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    classicalGradient (v - w) = classicalGradient v - classicalGradient w := by
  funext x
  ext j
  simp [classicalGradient, fderiv_sub (hv.differentiable (by simp) x)
    (hw.differentiable (by simp) x)]

variable [FiniteDimensional ℝ E]

/-- The weighted alternative requires no unweighted integrability at infinity. -/
theorem sobolev_three (h : HasWeakGradient ⊤ f G) (hg : MemLp G 2)
    (hs : MemLp f 6 ∨ MemLp (fun x ↦ (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • f x) 2) :
    MemLp f 6 ∧ eLpNorm f 6 volume ≤ ENNReal.ofReal S₃ * eLpNorm G 2 volume := by
  obtain ⟨_,hk,hc,hf,ht⟩ := exists_three_approximation h hg hs
  exact sobolev_three_of_limit hk hc hf hg ht

/-- Smooth compactly supported approximants with joint convergence in
the two norms of `sc:fourier:sobolev-three` (c). -/
theorem sobolev_three_approximation (h : HasWeakGradient ⊤ f G) (hg : MemLp G 2)
    (hs : MemLp f 6 ∨ MemLp (fun x ↦ (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • f x) 2) :
    ∃ v : ℕ → Domain 3 → E, (∀ n, HasCompactSupport (v n)) ∧ (∀ n, ContDiff ℝ ∞ (v n)) ∧
      Tendsto (fun n ↦ eLpNorm (v n - f) 6 volume +
        eLpNorm (classicalGradient (v n) - G) 2 volume) atTop (𝓝 0) := by
  obtain ⟨v,hk,hc,hf,ht⟩ := exists_three_approximation h hg hs
  refine ⟨v,hk,hc,?_⟩
  have hb := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal S₃) ht
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hb
  have ha := hb.add ht
  rw [zero_add] at ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha (fun _ ↦ zero_le) ?_
  intro n
  apply add_le_add_left
  rw [eLpNorm_sub_comm, eLpNorm_sub_comm (classicalGradient (v n)) G]
  have hD := classicalGradient_memLp ((hc n).of_le (by simp)) (hk n) 2
  have h₁ (m) : HasCompactSupport (v m - v n) := (hk m).sub (hk n)
  have h₂ (m) : ContDiff ℝ ∞ (v m - v n) := (hc m).sub (hc n)
  have h₃ : ∀ᵐ x ∂volume, Tendsto (fun m ↦ (v m - v n) x) atTop (𝓝 ((f - v n) x)) :=
    hf.mono fun x hx ↦ hx.sub_const (v n x)
  refine (sobolev_three_of_limit h₁ h₂ h₃ (hg.sub hD) ?_).2
  simp_rw [classicalGradient_sub (hc _) (hc n), sub_sub_sub_cancel_right]
  exact ht

end Curvature.Sobolev
