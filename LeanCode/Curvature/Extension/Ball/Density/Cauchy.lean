import Curvature.Extension.Ball.Density.SmoothBounds

/-!
# Continuity of the bounds along a smooth approximation

Take differences before estimating. Although the classical Hessian at
the inner sphere need not exist, the identity for differences is only
used away from that null sphere.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology

namespace Curvature.Extension.Ball.Density

open Sobolev

variable {d k : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f g : Domain d → E} {c : Domain d} {R : ℝ} {p : ℝ≥0∞}
    {F : ℕ → Domain d → E}

theorem size_tendsto {μ : Measure (Domain d)} (hp : 1 ≤ p)
    (hF : ∀ n, MemLp (F n) p μ) (hf : MemLp f p μ)
    (h : Tendsto (fun n ↦ eLpNorm (F n - f) p μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (F n) p μ) atTop (𝓝 (eLpNorm f p μ)) := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  simpa only [Lp.enorm_toLp] using ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF f hf).mpr h).enorm

theorem size_cauchy {μ : Measure (Domain d)} (hp : 1 ≤ p)
    (hF : ∀ n, MemLp (F n) p μ) (hf : MemLp f p μ)
    (h : Tendsto (fun n ↦ eLpNorm (F n - f) p μ) atTop (𝓝 0)) :
    Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (F q.1 - F q.2) p μ) atTop (𝓝 0) := by
  have ha : Tendsto (fun q : ℕ × ℕ ↦ q.1) atTop atTop :=
    tendsto_atTop.2 fun n ↦ eventually_atTop.2 ⟨(n,n), fun _ h ↦ h.1⟩
  have hb : Tendsto (fun q : ℕ × ℕ ↦ q.2) atTop atTop :=
    tendsto_atTop.2 fun n ↦ eventually_atTop.2 ⟨(n,n), fun _ h ↦ h.2⟩
  have ht := (h.comp ha).add (h.comp hb)
  rw [zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le)
  intro q
  simpa only [sub_sub_sub_cancel_right] using!
    eLpNorm_sub_le ((hF q.1).sub hf).1 ((hF q.2).sub hf).1 hp

theorem orderedSize_top (k : ℕ) (p : ℝ≥0∞) (f : Domain d → E)
    (G : Domain d → Gradient d E) (T : Domain d → Hessian d E) :
    orderedSize ⊤ k p f G T = eLpNorm f p volume +
      (if 1 ≤ k then eLpNorm G p volume else 0) +
      (if 2 ≤ k then eLpNorm T p volume else 0) := by
  simp [orderedSize]

theorem OrderedData.finite [NormedSpace ℝ E] {G : Domain d → Gradient d E}
    {T : Domain d → Hessian d E} {Ω : Opens (Domain d)} (h : OrderedData Ω k p f G T) :
    orderedSize Ω k p f G T < ⊤ :=
  orderedSize_finite h.value h.first h.second

theorem ordered_tendsto {G : Domain d → Gradient d E} {T : Domain d → Hessian d E}
    {A : ℕ → Domain d → Gradient d E} {B : ℕ → Domain d → Hessian d E}
    (Ω : Opens (Domain d)) (k : ℕ)
    (h : Tendsto (fun n ↦ eLpNorm (F n) p (volume.restrict (Ω : Set (Domain d)))) atTop
      (𝓝 (eLpNorm f p (volume.restrict (Ω : Set (Domain d))))))
    (hA : Tendsto (fun n ↦ eLpNorm (A n) p (volume.restrict (Ω : Set (Domain d)))) atTop
      (𝓝 (eLpNorm G p (volume.restrict (Ω : Set (Domain d))))))
    (hB : 2 ≤ k → Tendsto (fun n ↦ eLpNorm (B n) p (volume.restrict (Ω : Set (Domain d)))) atTop
      (𝓝 (eLpNorm T p (volume.restrict (Ω : Set (Domain d)))))) :
    Tendsto (fun n ↦ orderedSize Ω k p (F n) (A n) (B n)) atTop (𝓝 (orderedSize Ω k p f G T)) := by
  unfold orderedSize
  dsimp only
  refine Tendsto.add (h.add ?_) ?_
  · by_cases hk : 1 ≤ k
    · simpa only [if_pos hk] using hA
    · simp [hk]
  · by_cases hk : 2 ≤ k
    · simpa only [if_pos hk] using hB hk
    · simp [hk]

namespace Cutoff

variable [NeZero d] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (χ : Cutoff d) (hR : 0 < R) (hp : 1 ≤ p) (hpt : p < ⊤)

include hR hp hpt in
theorem smooth_mem (hf : ContDiff ℝ ∞ f) (c : Domain d) :
    MemLp (χ.extend c R f) p volume ∧ MemLp (D₁ (χ.extend c R f)) p volume ∧
      MemLp (D₂ (χ.extend c R f)) p volume := by
  have h₀ := memLp_ball_of_continuous hf.continuous p c R
  have h₁ := memLp_ball_of_continuous (D₁_continuous hf) p c R
  have h₂ := memLp_ball_of_continuous (D₂_continuous hf) p c R
  have hs : orderedSize (BallApprox.domain c R) 2 p f (D₁ f) (D₂ f) < ⊤ :=
    orderedSize_finite h₀ h₁ h₂
  have hh := (χ.smooth_bound hR hp hpt hf (c := c) (k := 2) le_rfl).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs)
  rw [orderedSize_top, if_pos (by decide : 1 ≤ 2), if_pos le_rfl, ENNReal.add_lt_top,
    ENNReal.add_lt_top] at hh
  exact ⟨χ.memLp hR hp hpt h₀, ⟨(χ.extend_D₁_bound hR hp hpt hf).1, hh.1.2⟩,
    ⟨(χ.extend_D₂_bound hR hp hpt hf).1, hh.2⟩⟩

include hR hp hpt in
theorem smooth_difference (hk : k ≤ 2) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    orderedSize ⊤ k p (χ.extend c R f - χ.extend c R g)
      (D₁ (χ.extend c R f) - D₁ (χ.extend c R g))
      (D₂ (χ.extend c R f) - D₂ (χ.extend c R g)) ≤
    ENNReal.ofReal (χ.bound k R p) *
      orderedSize (BallApprox.domain c R) k p (f-g) (D₁ f-D₁ g) (D₂ f-D₂ g) := by
  have hi := χ.smooth_bound (c := c) (f := f-g) hR hp hpt (hf.sub hg) hk
  have he : ∀ᵐ x ∂volume, ‖x - c‖ ≠ R := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx ↦ by
      simpa [mem_sphere, dist_eq_norm] using not_not.mp hx) (sphere_null c R)
  have he₁ : D₁ (χ.extend c R f - χ.extend c R g) =ᵐ[volume]
      D₁ (χ.extend c R f) - D₁ (χ.extend c R g) := by
    filter_upwards [he] with x hx using
      D₁_sub (χ.smooth_off_sphere hR (fun _ _ ↦ hf.contDiffAt) hx)
        (χ.smooth_off_sphere hR (fun _ _ ↦ hg.contDiffAt) hx)
  have he₂ : D₂ (χ.extend c R f - χ.extend c R g) =ᵐ[volume]
      D₂ (χ.extend c R f) - D₂ (χ.extend c R g) := by
    filter_upwards [he] with x hx using
      D₂_sub (χ.smooth_off_sphere hR (fun _ _ ↦ hf.contDiffAt) hx)
        (χ.smooth_off_sphere hR (fun _ _ ↦ hg.contDiffAt) hx)
  rw [χ.extend_sub, orderedSize_top, eLpNorm_congr_ae he₁, eLpNorm_congr_ae he₂,
    show D₁ (f-g) = D₁ f - D₁ g from funext fun _ ↦ D₁_sub hf.contDiffAt hg.contDiffAt,
    show D₂ (f-g) = D₂ f - D₂ g from funext fun _ ↦ D₂_sub hf.contDiffAt hg.contDiffAt,
    ← orderedSize_top] at hi
  exact hi

omit [FiniteDimensional ℝ E] in
include hR hp hpt in
theorem tendsto_value {c : Domain d}
    (hF : ∀ n, MemLp (F n) p (volume.restrict (ball c R)))
    (hf : MemLp f p (volume.restrict (ball c R)))
    (h : Tendsto (fun n ↦ eLpNorm (F n - f) p (volume.restrict (ball c R))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (χ.extend c R (F n) - χ.extend c R f) p volume) atTop (𝓝 0) := by
  have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (M₀ d p)) h (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le)
  intro n
  dsimp only
  rw [← χ.extend_sub]
  exact (χ.extend_bound hR hp hpt ((hF n).sub hf).1).2

include hR hp hpt in
theorem smooth_cauchy (hk : k ≤ 2) (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (h : Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (F q.1 - F q.2) p (volume.restrict (ball c R)))
      atTop (𝓝 0))
    (hA : Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (D₁ (F q.1) - D₁ (F q.2)) p
      (volume.restrict (ball c R))) atTop (𝓝 0))
    (hB : 2 ≤ k → Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (D₂ (F q.1) - D₂ (F q.2)) p
      (volume.restrict (ball c R))) atTop (𝓝 0)) :
    Tendsto (fun q : ℕ × ℕ ↦ orderedSize ⊤ k p (χ.extend c R (F q.1) - χ.extend c R (F q.2))
      (D₁ (χ.extend c R (F q.1)) - D₁ (χ.extend c R (F q.2)))
      (D₂ (χ.extend c R (F q.1)) - D₂ (χ.extend c R (F q.2)))) atTop (𝓝 0) := by
  let U := BallApprox.domain c R
  have hi : Tendsto (fun q : ℕ × ℕ ↦ orderedSize U k p (F q.1 - F q.2)
      (D₁ (F q.1) - D₁ (F q.2)) (D₂ (F q.1) - D₂ (F q.2))) atTop (𝓝 0) := by
    have he : (U : Set (Domain d)) = ball c R := rfl
    simp only [orderedSize, he]
    rw [← add_zero (0:ℝ≥0∞), ← add_zero (0:ℝ≥0∞)]
    refine Tendsto.add (h.add ?_) ?_
    · by_cases hh : 1 ≤ k
      · simpa only [if_pos hh] using hA
      · simp [hh]
    · by_cases hh : 2 ≤ k
      · simpa only [if_pos hh, add_zero] using hB hh
      · simp [hh]
  have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (χ.bound k R p)) hi
    (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le)
    fun _ ↦ χ.smooth_difference hR hp hpt hk (hF _) (hF _)

end Cutoff
end Curvature.Extension.Ball.Density
