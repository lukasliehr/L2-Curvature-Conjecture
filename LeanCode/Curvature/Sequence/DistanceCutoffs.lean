import Curvature.Sequence.DistanceCutoffs.Exhaustion
import Curvature.Sequence.DistanceCutoffs.Sum

/-!
# Compact distance cutoffs on a complete Riemannian manifold

For `st:sequence:distance-cutoffs`, work with the length metric on each
component, including the case of infinitely many components. The same
family supplies the approximation, covector and directional estimates
and the pointwise limits. The integer sequence uses radii n+1.
-/

open Filter Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Sequence
open DistanceCutoffs

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {g : BilinearField 𝓘(ℝ,E) M}

local notation "I₀" => 𝓘(ℝ,E)

structure DistanceCutoff (hg : IsRiemannian 𝓘(ℝ,E) g) (R : ℝ) (w χ : M → ℝ) : Prop where
  continuous : Continuous w
  compact : HasCompactSupport w
  range : ∀ p, w p ∈ Icc (0:ℝ) 1
  lipschitz : ∀ x y, hg.edist x y ≠ ⊤ → |w x - w y| ≤ (1/R) * (hg.edist x y).toReal
  smooth : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ χ
  support : HasCompactSupport χ
  bounds : ∀ p, χ p ∈ Icc (0:ℝ) 1
  error : ∀ p, |χ p - w p| ≤ 1/R
  directional : ∀ p v, |mvfderiv I₀ χ p v| ≤ (3/R) * Real.sqrt (g p v v)
  norm : ∀ p, Real.sqrt (mvfderiv I₀ χ p ((g p).inverse (mvfderiv I₀ χ p))) ≤ 3/R

theorem DistanceCutoff.component_lipschitz [T2Space M]
    {hg : IsRiemannian 𝓘(ℝ,E) g} {R : ℝ} {w χ : M → ℝ}
    (h : DistanceCutoff hg R w χ) (hR : 0 < R) (p : M) :
    letI := hg.componentMetric p
    LipschitzWith (Real.toNNReal (1/R)) (fun x : connectedComponent p => w x.val) := by
  letI := hg.componentMetric p
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.coe_toNNReal _ (by positivity)]
  exact h.lipschitz x y (hg.component_finite p x y)

variable [T2Space M] [SecondCountableTopology M] (hg : IsRiemannian 𝓘(ℝ,E) g)

theorem distance_cutoffs (hc : hg.LengthComplete) :
    ∃ w χ : ℝ → M → ℝ, (∀ R > 0, DistanceCutoff hg R (w R) (χ R)) ∧
      (∀ p, Tendsto (fun R => w R p) atTop (𝓝 1)) ∧
      ∀ p, Tendsto (fun R => χ R p) atTop (𝓝 1) := by
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let K := CompactExhaustion.choice M
  let w := fun R : ℝ => distance hg R (K ⌊R⌋₊)
  have he (p : M) : ∀ᶠ R in atTop, w R p = 1 := by
    obtain ⟨n,hn⟩ := K.exists_mem p
    filter_upwards [eventually_ge_atTop (n:ℝ)] with R hR
    exact distance_eq_one hg (K.subset (Nat.le_floor hR) hn)
  have hh (R : ℝ) : ∃ χ : M → ℝ, 0 < R → DistanceCutoff hg R (w R) χ := by
    by_cases hR : 0 < R
    · have hk := distance_compact hg hc hR (K.isCompact ⌊R⌋₊)
      have hr := distance_mem hg hR (K ⌊R⌋₊)
      have hl := distance_lipschitz hg hR (K ⌊R⌋₊)
      obtain ⟨χ,hχ,hχk,hb,hd⟩ := smooth_approximation hg (by positivity) hk hr hl
      rw [← mul_div_assoc, mul_one] at hd
      refine ⟨χ,fun _ => ⟨distance_continuous hg R _,hk,hr,hl,hχ,hχk,
        fun p => (hb p).1,fun p => (hb p).2,hd,?_⟩⟩
      intro p
      let v := gradient I₀ g χ p
      have hv : 0 ≤ g p v v := by
        by_cases h : v = 0
        · simp [h]
        · exact (hg.positive p _ h).le
      change Real.sqrt (mvfderiv I₀ χ p v) ≤ _
      have h := hd p v
      have hq : mvfderiv I₀ χ p v = g p v v := (hg.gradient_pairing χ p v).symm
      rw [hq]
      rw [hq,abs_of_nonneg hv] at h
      by_cases h₀ : Real.sqrt (g p v v) = 0
      · rw [h₀]; positivity
      exact le_of_mul_le_mul_right (by rw [← sq,Real.sq_sqrt hv]; exact h)
        (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h₀))
    · exact ⟨0,fun h => (hR h).elim⟩
  choose χ hχ using hh
  refine ⟨w,χ,hχ,fun p => tendsto_const_nhds.congr' ((he p).mono fun _ hh => hh.symm),fun p => ?_⟩
  have ht : Tendsto (fun R : ℝ => 1 - 1/R) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_inv_atTop_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards [he p,eventually_gt_atTop (0:ℝ)] with R hp hR
    have H := (abs_le.mp ((hχ R hR).error p)).1
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR using ((hχ R hR).bounds p).2

theorem distance_cutoffs_of_components
    (hc : ∀ p : M, letI := hg.componentMetric p; CompleteSpace (connectedComponent p)) :
    ∃ w χ : ℝ → M → ℝ, (∀ R > 0, DistanceCutoff hg R (w R) (χ R)) ∧
      (∀ p, Tendsto (fun R => w R p) atTop (𝓝 1)) ∧
      ∀ p, Tendsto (fun R => χ R p) atTop (𝓝 1) :=
  distance_cutoffs hg (complete_of_components hg hc)

theorem integer_cutoffs (hc : hg.LengthComplete) :
    ∃ χ : ℕ → M → ℝ, (∀ n, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
      (∀ p, χ n p ∈ Icc (0:ℝ) 1) ∧
      (∀ p v, |mvfderiv I₀ (χ n) p v| ≤ (3/(n+1:ℝ)) * Real.sqrt (g p v v)) ∧
      ∀ p, Real.sqrt (mvfderiv I₀ (χ n) p ((g p).inverse (mvfderiv I₀ (χ n) p))) ≤
        3/(n+1:ℝ)) ∧ ∀ p, Tendsto (fun n => χ n p) atTop (𝓝 1) := by
  obtain ⟨_,χ,hh,_,ht⟩ := distance_cutoffs hg hc
  refine ⟨fun n => χ (n+1:ℝ),fun n => ?_,fun p => (ht p).comp ?_⟩
  · have h := hh (n+1:ℝ) (by positivity)
    exact ⟨h.smooth,h.support,h.bounds,h.directional,h.norm⟩
  · exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

end Curvature.Sequence
