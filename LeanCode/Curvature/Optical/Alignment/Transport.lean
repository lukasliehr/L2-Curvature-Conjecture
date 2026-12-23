import Curvature.Optical.Alignment.Transport.Short

/-!
# Planar transport with spatial bounds on the damping

Lemma `st:a16-alignment:transport`. The two finite sums of the equation have primitives estimated by
the integrated products of `st:planar:euclidean`. The matrix term is absorbed on `N` short pieces of
the time interval, where `N` depends only on `K` and on the fixed bilinear maps. The matrix is a
list acting by a fixed bilinear map, which contains the entrywise action of square matrices.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Alignment

open Bootstrap.Integrated (term derivativeCost coeffCost)
open Bootstrap.Joint (Estimate)
open Fourier.ProductL2 (slice)
open Hodge (WeakTime)
open PlanarTransport
open Planar.Bands (realFourier fixedRealFourier)
open Sharp (Cutoff X slab)
open Sharp.Euclidean (energy M M_eq SliceGradient)

variable {S : ℝ}

namespace PlanarTransport

/-- For lists smooth up to the caps the coefficient class is given by classical derivatives. -/
theorem classical_multiplier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v : ℝ × X → E} (hS : 0 < S)
    (hv : ContDiffOn ℝ ∞ v (Icc (0:ℝ) S ×ˢ (univ : Set X)))
    (h : eLpNorm (slabGradient v) 2 (slab S) < ⊤) : SliceGradient S v (slabGradient v) ∧
      M S v = eLpNorm (slabGradient v) 2 (slab S) + Sharp.Q S v := by
  letI := FiniteDimensional.complete ℝ E
  have hg : SliceGradient S v (slabGradient v) := by
    refine ⟨⟨strip_measurable (slabGradient_continuous hS hv),h⟩,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact FixedFace.Traces.classical_weak ((slice_smooth hv ht).of_le (by simp))
  exact ⟨hg,M_eq hg⟩

end PlanarTransport

/-- Lemma `st:a16-alignment:transport`. The weak time derivatives `p'` of the primitives are given
functions. The finite energy includes the membership in the slab `H¹` space and the trace at time
zero of the continuous representative. The coefficients `a` need no smoothness. -/
theorem planar_transport (C : Cutoff) {ι κ E W : Type*} [Fintype ι] [Fintype κ]
    {A P : ι → Type*} {G H : κ → Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [∀ i, NormedAddCommGroup (A i)] [∀ i, InnerProductSpace ℝ (A i)]
    [∀ i, FiniteDimensional ℝ (A i)] [∀ i, NormedAddCommGroup (P i)]
    [∀ i, InnerProductSpace ℝ (P i)] [∀ i, FiniteDimensional ℝ (P i)]
    [∀ k, NormedAddCommGroup (G k)] [∀ k, InnerProductSpace ℝ (G k)]
    [∀ k, FiniteDimensional ℝ (G k)] [∀ k, NormedAddCommGroup (H k)]
    [∀ k, InnerProductSpace ℝ (H k)] [∀ k, FiniteDimensional ℝ (H k)]
    (β : ∀ i, A i →L[ℝ] P i →L[ℝ] E) (γ : ∀ k, G k →L[ℝ] H k →L[ℝ] E) (δ : W →L[ℝ] E →L[ℝ] E)
    {K : ℝ} (hK : 1 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ {S η : ℝ}, S ∈ Ioc 0 1 → η ∈ Icc 0 1 →
      ∀ {u : ℝ × X → E} {a : ∀ i, ℝ × X → A i} {p p' : ∀ i, ℝ × X → P i}
        {g : ∀ k, ℝ × X → G k} {h : ∀ k, ℝ × X → H k} {v : ℝ × X → W} {O : Set X},
      ContDiffOn ℝ ∞ u (Icc (0:ℝ) S ×ˢ univ) → IsCompact O →
      (∀ z : ℝ × X, z.2 ∉ O → u z = 0) →
      (∀ k, ContDiffOn ℝ ∞ (g k) (Icc (0:ℝ) S ×ˢ univ)) →
      ContDiffOn ℝ ∞ v (Icc (0:ℝ) S ×ˢ univ) →
      (∀ k, MemLp (h k) 2 (slab S)) → (∀ i, WeakTime S (p i) (p' i)) →
      WeakTime S u (∑ i, term (β i) (a i) (p' i) + ∑ k, term (γ k) (g k) (h k) + term δ v u) →
      ∑ i, (energy S (a i) + eLpNorm (a i) ⊤ (slab S)) +
        ∑ k, (eLpNorm (g k) ⊤ (slab S) + eLpNorm (slabGradient (g k)) 2 (slab S) +
          Sharp.Q S (g k)) ≤ ENNReal.ofReal K →
      ∑ i, energy S (p i) + ∑ k, realFourier C 2 S (h k) + (eLpNorm v 2 (slab S) +
        eLpNorm (slabGradient v) 2 (slab S) + Sharp.Q S v) ≤ ENNReal.ofReal (K*η) →
      realFourier C ⊤ S u ≤ ENNReal.ofReal B *
        (fixedRealFourier C (slice volume u 0) + ENNReal.ofReal η) := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  set c := pieceCost (coeffCost δ*K) (pieces (coeffCost δ*K)) with hc
  have hc₀ : 0 ≤ c := pieceCost_nonneg (mul_nonneg (coeffCost_nonneg δ) hK₀) _
  set D := ∑ i, derivativeCost (β i) + ∑ k, coeffCost (γ k) with hD
  have hD₁ : 0 ≤ ∑ i, derivativeCost (β i) :=
    Finset.sum_nonneg fun i _ => derivativeCost_nonneg (β i)
  have hD₂ : 0 ≤ ∑ k, coeffCost (γ k) := Finset.sum_nonneg fun k _ => coeffCost_nonneg (γ k)
  have hD₀ : 0 ≤ D := add_nonneg hD₁ hD₂
  set m := max 1 (D*K^2) with hm
  have hm₀ : 0 ≤ m := zero_le_one.trans (le_max_left _ _)
  refine ⟨c*m+1,by positivity,?_⟩
  intro S η hS hη u a p p' g h v O hu hO h₀ hg hv hh hp hw h₁ h₂
  have ha₁ (i) : energy S (a i) ≤ ENNReal.ofReal K := le_trans (le_self_add.trans
    (Finset.single_le_sum (f := fun i => energy S (a i) + eLpNorm (a i) ⊤ (slab S))
      (fun _ _ => zero_le) (Finset.mem_univ i))) (le_self_add.trans h₁)
  have hp₁ (i) : energy S (p i) ≤ ENNReal.ofReal (K*η) :=
    (Finset.single_le_sum (f := fun i => energy S (p i)) (fun _ _ => zero_le)
      (Finset.mem_univ i)).trans ((le_self_add.trans le_self_add).trans h₂)
  have hg₁ (k) : eLpNorm (slabGradient (g k)) 2 (slab S) + Sharp.Q S (g k) ≤ ENNReal.ofReal K := by
    refine le_trans ?_ (le_add_self.trans h₁)
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => eLpNorm (g k) ⊤ (slab S) +
      eLpNorm (slabGradient (g k)) 2 (slab S) + Sharp.Q S (g k)) (fun _ _ => zero_le)
      (Finset.mem_univ k))
    exact add_le_add le_add_self le_rfl
  have hh₁ (k) : realFourier C 2 S (h k) ≤ ENNReal.ofReal (K*η) :=
    (Finset.single_le_sum (f := fun k => realFourier C 2 S (h k)) (fun _ _ => zero_le)
      (Finset.mem_univ k)).trans ((le_add_self.trans le_self_add).trans h₂)
  have hv₁ : eLpNorm (slabGradient v) 2 (slab S) + Sharp.Q S v ≤ ENNReal.ofReal K :=
    (add_le_add le_add_self le_rfl).trans ((le_add_self.trans h₂).trans
      (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hK₀ hη.2)))
  have hfin (r : ℝ) : ENNReal.ofReal r < ⊤ := ENNReal.ofReal_lt_top
  have mg (k) := (classical_multiplier hS.1 (hg k)
    (le_self_add.trans_lt ((hg₁ k).trans_lt (hfin _)))).2
  have mv := (classical_multiplier hS.1 hv (le_self_add.trans_lt (hv₁.trans_lt (hfin _)))).2
  have e₁ : Estimate C S (∑ i, term (β i) (a i) (p' i))
      (∑ i, ENNReal.ofReal (derivativeCost (β i)) *
        (ENNReal.ofReal K * ENNReal.ofReal (K*η))) :=
    estimate_sum _ fun i _ => (derivative_estimate (β i) hS.1 ((ha₁ i).trans_lt (hfin _))
      ((hp₁ i).trans_lt (hfin _)) (hp i)).mono (by
        rw [mul_assoc]
        exact mul_le_mul_right (mul_le_mul' (ha₁ i) (hp₁ i)) _)
  have e₂ : Estimate C S (∑ k, term (γ k) (g k) (h k)) (∑ k, ENNReal.ofReal (coeffCost (γ k)) *
      (ENNReal.ofReal K * ENNReal.ofReal (K*η))) :=
    estimate_sum _ fun k _ => (coefficient_estimate (γ k) hS.1
      (strip_measurable (hg k).continuousOn) ((mg k).trans_lt ((hg₁ k).trans_lt (hfin _))) (hh k)
      ((hh₁ k).trans_lt (hfin _))).mono (by
        rw [mul_assoc,mg k]
        exact mul_le_mul_right (mul_le_mul' (hg₁ k) (hh₁ k)) _)
  have hf := (e₁.add e₂).mono (D := ENNReal.ofReal m * ENNReal.ofReal η) (by
    rw [← Finset.sum_mul,← Finset.sum_mul,← add_mul,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ => derivativeCost_nonneg (β i),
      ← ENNReal.ofReal_sum_of_nonneg fun k _ => coeffCost_nonneg (γ k),
      ← ENNReal.ofReal_add hD₁ hD₂,← ENNReal.ofReal_mul hK₀,← ENNReal.ofReal_mul hD₀,
      ← ENNReal.ofReal_mul hm₀]
    refine ENNReal.ofReal_le_ofReal ?_
    calc D*(K*(K*η)) = D*K^2*η := by ring
      _ ≤ m*η := mul_le_mul_of_nonneg_right (le_max_right _ _) hη.1)
  refine (absorb_matrix hS hu hw hf (strip_measurable hv.continuousOn) hK₀ (mv.trans_le hv₁)
    (slice_memLp hS.1 hu hO h₀ (left_mem_Icc.mpr hS.1.le)) (slab_memLp hS hu hO h₀)
    (blocks_finite C hS.1 hu hO h₀)).trans ?_
  have hm₁ : (1:ℝ≥0∞) ≤ ENNReal.ofReal m := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  calc _ ≤ ENNReal.ofReal c * (ENNReal.ofReal m * fixedRealFourier C (slice volume u 0) +
        ENNReal.ofReal m * ENNReal.ofReal η) :=
        mul_le_mul_right (add_le_add (le_mul_of_one_le_left zero_le hm₁) le_rfl) _
    _ = ENNReal.ofReal (c*m) * (fixedRealFourier C (slice volume u 0) + ENNReal.ofReal η) := by
        rw [← mul_add,← mul_assoc,← ENNReal.ofReal_mul hc₀]
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

end Curvature.Optical.Alignment
