import Curvature.Green.Conventions.Test
import Curvature.LeafInverse.Chart
import Curvature.Sobolev.Three

/-!
# The weak energy identity

For `st:a25-leaf-inverse:sobolev`. Compact smooth functions approximate `u ∈ L⁶` with `du ∈ L²`
simultaneously in both norms. Hölder's inequality passes to the limit on both sides of the weak
equation, with the exponents `2,2` and `6/5,6`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LeafInverse
open Elliptic.Flat (grad)
open Green (Covector WeakDifferential covectorLength pair)
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable)
open GlobalChart (metric)

section Products

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {f a b : α → ℝ} {p r : ℝ≥0∞}

/-- Hölder's inequality for a function dominated by a product. -/
theorem product_integral [ENNReal.HolderTriple p r 1] (hf : AEStronglyMeasurable f μ)
    (h : ∀ x, |f x| ≤ a x * b x) (ha : MemLp a p μ) (hb : MemLp b r μ) :
    Integrable f μ ∧ ‖∫ x, f x ∂μ‖ₑ ≤ eLpNorm a p μ * eLpNorm b r μ := by
  have hm : MemLp (a • b) 1 μ := hb.smul ha
  have hn (x) : ‖f x‖ ≤ ‖(a • b) x‖ := (h x).trans (le_abs_self _)
  refine ⟨(memLp_one_iff_integrable.mp hm).mono hf (.of_forall hn),?_⟩
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_enorm]
  exact (eLpNorm_mono hn).trans (eLpNorm_smul_le_mul_eLpNorm hb.1 ha.1)

/-- Convergence of pairings from convergence of one factor in the norm. -/
theorem tendsto_of_product {F : ℕ → ℝ} {L : ℝ} {A : ℝ≥0∞} {B : ℕ → ℝ≥0∞} (hA : A ≠ ⊤)
    (h : ∀ n, ‖F n - L‖ₑ ≤ A * B n) (hB : Tendsto B atTop (𝓝 0)) : Tendsto F atTop (𝓝 L) := by
  rw [tendsto_iff_edist_tendsto_0]
  have hz := ENNReal.Tendsto.const_mul (a := A) hB (Or.inr hA)
  rw [mul_zero] at hz
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => zero_le)
    fun n => (edist_eq_enorm_sub _ _).trans_le (h n)

end Products

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {g : BilinearField I M}
    (z : Diffeomorph I I M X ∞) {hg : IsRiemannian I g} {Λ : ℝ} {u h : M → ℝ} {q : Covector M}

omit [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- Compact smooth functions of the chart are tests on the leaf. -/
theorem test_comp {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Green.Test (univ : Set M) ∞ (φ ∘ z) := by
  refine ⟨(hφ.contMDiff.comp z.contMDiff).contMDiffOn,?_⟩
  have hc : HasCompactSupport (φ ∘ z) := hk.comp_homeomorph z.toHomeomorph
  exact hc.comp_homeomorph (Homeomorph.Set.univ M)

/-- The energy of a weak solution is its pairing with the source. -/
theorem energy_identity (hΛ : 1 ≤ Λ) (hc : Comparable (metric g z) Λ)
    (hu : WeakDifferential hg univ u q) (h₆ : MemLp u 6 (volumeMeasure hg))
    (h₂ : MemLp (covectorLength g q) 2 (volumeMeasure hg))
    (hh : MemLp h (6/5) (volumeMeasure hg))
    (he : ∀ φ : M → ℝ, Green.Test univ ∞ φ →
      ∫ x, pair g q (mvfderiv I φ) x ∂volumeMeasure hg = -∫ x, h x * φ x ∂volumeMeasure hg) :
    ∫ x, covectorLength g q x ^ 2 ∂volumeMeasure hg =
      -∫ x, u x * h x ∂volumeMeasure hg := by
  have hq := coords_measurable z hu.differential
  have hG := coords_mem z hg hΛ hc (p := 2) (by norm_num) hq h₂
  have hU : MemLp (u ∘ z.symm) 6 volume := ⟨(measurable_iff z hg hΛ hc).mp h₆.1,
    (scalar_norms z hg hΛ hc u (p := 6) (by norm_num)).1.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₆.2)⟩
  obtain ⟨v,hk,hv,ht⟩ := Sobolev.sobolev_three_approximation (coords_weak z hu) hG (Or.inl hU)
  let φ := fun n => v n ∘ z
  let d := fun n => fun x : M => mvfderiv I (φ n) x - q x
  have hφ (n) : ContMDiff I ℝ₀ ∞ (φ n) := (hv n).contMDiff.comp z.contMDiff
  have hd (n) : coords z (mvfderiv I (φ n)) = grad (v n) := by
    rw [coords_differential z (hφ n)]
    exact congrArg grad (funext fun x => congrArg (v n) (z.apply_symm_apply x))
  have hd' (n) : coords z (d n) = grad (v n) - coords z q := by
    rw [← hd n]
    rfl
  have hm (n) : AEStronglyMeasurable (grad (v n)) volume :=
    (Elliptic.Flat.grad_smooth (hv n)).continuous.aestronglyMeasurable
  have hs (n) : MemLp (grad (v n)) 2 volume :=
    (Elliptic.Flat.grad_smooth (hv n)).continuous.memLp_of_hasCompactSupport
      (Sobolev.classicalGradient_compact (hk n))
  have hdm (n) : MemLp (covectorLength g (d n)) 2 (volumeMeasure hg) := by
    have h₀ : MemLp (coords z (d n)) 2 volume := (hd' n).symm ▸ (hs n).sub hG
    exact ⟨length_measurable z hg hΛ hc h₀.1,(coords_norms z hg hΛ hc _ (by norm_num)).2.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₀.2)⟩
  have hφm (n) : MemLp (φ n - u) 6 (volumeMeasure hg) := by
    have h₀ : MemLp ((φ n - u) ∘ z.symm) 6 volume := by
      have h₁ : (φ n - u) ∘ z.symm = v n - u ∘ z.symm := by
        funext x
        exact congrArg (fun y => v n y - u (z.symm x)) (z.apply_symm_apply x)
      rw [h₁]
      exact ((hv n).continuous.memLp_of_hasCompactSupport (hk n)).sub hU
    exact ⟨(measurable_iff z hg hΛ hc).mpr h₀.1,
      (scalar_norms z hg hΛ hc _ (by norm_num)).2.trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₀.2)⟩
  have ht₆ : Tendsto (fun n => eLpNorm (φ n - u) 6 (volumeMeasure hg)) atTop (𝓝 0) := by
    have h₀ := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Λ^(3/2:ℝ))) ht
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h₀
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₀ (fun _ => zero_le)
      fun n => ?_
    refine (scalar_norms z hg hΛ hc (φ n - u) (p := 6) (by norm_num)).2.trans ?_
    refine mul_le_mul_right (le_trans (le_of_eq ?_) le_self_add) _
    congr 1
    funext x
    exact congrArg (fun y => v n y - u (z.symm x)) (z.apply_symm_apply x)
  have ht₂ : Tendsto (fun n => eLpNorm (covectorLength g (d n)) 2 (volumeMeasure hg)) atTop
      (𝓝 0) := by
    have h₀ := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Λ^2)) ht
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h₀
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₀ (fun _ => zero_le)
      fun n => ?_
    refine (coords_norms z hg hΛ hc (d n) (p := 2) (by norm_num)).2.trans ?_
    refine mul_le_mul_right (le_trans (le_of_eq ?_) le_add_self) _
    rw [hd' n]
    rfl
  haveI : ENNReal.HolderTriple (6/5) 6 1 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have hqq := product_integral (pair_measurable z hg hΛ hc hq hq) (pair_abs_le hg q q) h₂ h₂
  have hqd (n) := product_integral (pair_measurable z hg hΛ hc hq
    ((hd' n).symm ▸ ((hs n).sub hG).1 : AEStronglyMeasurable (coords z (d n)) volume))
    (pair_abs_le hg q (d n)) h₂ (hdm n)
  have hhu := product_integral (hh.1.mul h₆.1) (fun x => by
    simpa only [Pi.mul_apply,abs_mul,Real.norm_eq_abs] using le_rfl) hh.norm h₆.norm
  have hhd (n) := product_integral (hh.1.mul (hφm n).1) (fun x => by
    simpa only [Pi.mul_apply,abs_mul,Real.norm_eq_abs] using le_rfl) hh.norm (hφm n).norm
  have hl : Tendsto (fun n => ∫ x, pair g q (mvfderiv I (φ n)) x ∂volumeMeasure hg) atTop
      (𝓝 (∫ x, pair g q q x ∂volumeMeasure hg)) := by
    refine tendsto_of_product h₂.2.ne (fun n => ?_) ht₂
    refine le_trans (le_of_eq ?_) (hqd n).2
    have hx (x : M) : pair g q (mvfderiv I (φ n)) x = pair g q (d n) x + pair g q q x := by
      simp only [pair,d,map_sub,sub_add_cancel]
    simp only [hx]
    rw [integral_add (hqd n).1 hqq.1,add_sub_cancel_right]
  have hr : Tendsto (fun n => ∫ x, h x * φ n x ∂volumeMeasure hg) atTop
      (𝓝 (∫ x, h x * u x ∂volumeMeasure hg)) := by
    refine tendsto_of_product hh.norm.2.ne (fun n => ?_) (ht₆.congr fun n =>
      (eLpNorm_norm (φ n - u)).symm)
    refine le_trans (le_of_eq ?_) (hhd n).2
    have hx (x : M) : h x * φ n x = (h * (φ n - u)) x + (h * u) x := by
      simp only [Pi.mul_apply,Pi.sub_apply]
      ring
    simp only [hx]
    rw [integral_add (hhd n).1 hhu.1]
    exact congrArg _ (add_sub_cancel_right _ _)
  have hf := tendsto_nhds_unique hl (hr.neg.congr fun n =>
    (he (φ n) (test_comp z (hv n) (hk n))).symm)
  simp only [Green.covectorLength_sq hg]
  rw [hf]
  simp only [mul_comm]

end Curvature.LeafInverse
