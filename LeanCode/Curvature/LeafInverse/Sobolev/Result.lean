import Curvature.LeafInverse.Sobolev

/-!
# Sobolev, interpolation and the weak energy identity

`st:a25-leaf-inverse:sobolev`. All clauses hold with one constant, which is defined before the
manifold, its chart and frame and the functions. It depends only on the comparison factor `Λ` of the
metric in the global chart. The text has `Λ = 2`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LeafInverse
open Green (Covector WeakDifferential covectorLength pair)
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable)
open GlobalChart (metric)

local notation "I" => 𝓘(ℝ,X)

/-- The exponents of the text. -/
def gradientExponents : Set ℝ := {2,3/2,14/9}

/-- The sum of the factors of the three potential estimates. -/
def gainSum : ℝ := gainCost 2 + gainCost (3/2) + gainCost (14/9)

/-- The constant of the lemma for the comparison factor `Λ`. -/
def leafCost (Λ : ℝ) : ℝ := Λ^4 * (1 + supCost) * (1 + 3 * (Λ^4 * gainSum))

theorem gainCost_le {p : ℝ} (hp : p ∈ gradientExponents) : gainCost p ≤ gainSum := by
  have h₁ := gainCost_nonneg 2
  have h₂ := gainCost_nonneg (3/2)
  have h₃ := gainCost_nonneg (14/9)
  unfold gainSum
  rcases hp with rfl | rfl | rfl <;> linarith

theorem gainSum_nonneg : 0 ≤ gainSum :=
  (gainCost_nonneg 2).trans (gainCost_le (Or.inl rfl))

theorem exponent_range {p : ℝ} (hp : p ∈ gradientExponents) : 1 < p ∧ p < 3 := by
  rcases hp with rfl | rfl | rfl <;> norm_num

section Constants

variable {Λ : ℝ} (hΛ : 1 ≤ Λ)
include hΛ

theorem gain_le : Λ^4 * gainSum ≤ leafCost Λ := by
  have h₁ := supCost_nonneg
  have h₂ : 0 ≤ Λ^4 * gainSum := mul_nonneg (by positivity) gainSum_nonneg
  have h₃ : 1 ≤ Λ^4 * (1 + supCost) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΛ) (by linarith)
  unfold leafCost
  exact le_trans (by linarith) (le_mul_of_one_le_left (by linarith) h₃)

theorem sup_le : Λ^4 * supCost ≤ leafCost Λ := by
  have h₁ := supCost_nonneg
  have h₂ : 0 ≤ Λ^4 * gainSum := mul_nonneg (by positivity) gainSum_nonneg
  unfold leafCost
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (by linarith))
  gcongr
  linarith

theorem second_le : Λ^4 * supCost * (3 * (Λ^4 * gainCost 2)) ≤ leafCost Λ := by
  have h₁ := supCost_nonneg
  have h₂ := gainCost_nonneg 2
  have h₃ : Λ^4 * gainCost 2 ≤ Λ^4 * gainSum :=
    mul_le_mul_of_nonneg_left (gainCost_le (Or.inl rfl)) (by positivity)
  unfold leafCost
  gcongr
  · linarith
  · linarith

theorem leafCost_ge_one : 1 ≤ leafCost Λ := by
  have h₁ := supCost_nonneg
  have h₂ : 0 ≤ Λ^4 * gainSum := mul_nonneg (by positivity) gainSum_nonneg
  unfold leafCost
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΛ) (by linarith)) (by linarith)

end Constants

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {g : BilinearField I M}
    (z : Diffeomorph I I M X ∞) {Λ : ℝ}

/-- `st:a25-leaf-inverse:sobolev` for a metric with `Λ⁻¹ ≤ g ≤ Λ` in the global chart. -/
theorem sobolev_leaf (hg : IsRiemannian I g) (hΛ : 1 ≤ Λ) (hc : Comparable (metric g z) Λ) :
    (∀ p ∈ gradientExponents, ∀ (u : M → ℝ) (q : Covector M), WeakDifferential hg univ u q →
      MemLp (covectorLength g q) (ENNReal.ofReal p) (volumeMeasure hg) →
      ∃ c : ℝ, MemLp (fun x => u x - c) (ENNReal.ofReal (gain p)) (volumeMeasure hg) ∧
        (∀ d : ℝ, MemLp (fun x => u x - d) (ENNReal.ofReal (gain p)) (volumeMeasure hg) →
          d = c) ∧
        eLpNorm (fun x => u x - c) (ENNReal.ofReal (gain p)) (volumeMeasure hg) ≤
          ENNReal.ofReal (leafCost Λ) *
            eLpNorm (covectorLength g q) (ENNReal.ofReal p) (volumeMeasure hg) ∧
        ∀ s : ℝ≥0∞, 1 ≤ s → s ≠ ⊤ → MemLp u s (volumeMeasure hg) → c = 0) ∧
    (∀ (V : M → ℝ) (q : Covector M), WeakDifferential hg univ V q →
      MemLp V 6 (volumeMeasure hg) → MemLp (covectorLength g q) 6 (volumeMeasure hg) →
      eLpNorm V ⊤ (volumeMeasure hg) ≤ ENNReal.ofReal (leafCost Λ) *
        (eLpNorm V 6 (volumeMeasure hg) ^ (1/2:ℝ) *
          (eLpNorm (covectorLength g q) 6 (volumeMeasure hg) +
            eLpNorm V 6 (volumeMeasure hg)) ^ (1/2:ℝ)) ∧
      eLpNorm V ⊤ (volumeMeasure hg) ≤ ENNReal.ofReal (leafCost Λ) *
        (eLpNorm (covectorLength g q) 6 (volumeMeasure hg) + eLpNorm V 6 (volumeMeasure hg))) ∧
    (∀ (F : Frame g) (u : M → ℝ) (q : Covector M) (r : Fin 3 → Covector M),
      WeakDifferential hg univ u q → (∀ j, WeakDifferential hg univ (F.component q j) (r j)) →
      MemLp u 6 (volumeMeasure hg) → MemLp (covectorLength g q) 2 (volumeMeasure hg) →
      MemLp (F.secondSize r) 2 (volumeMeasure hg) →
      eLpNorm u ⊤ (volumeMeasure hg) ≤ ENNReal.ofReal (leafCost Λ) *
        (eLpNorm (covectorLength g q) 2 (volumeMeasure hg) ^ (1/2:ℝ) *
          (eLpNorm (F.secondSize r) 2 (volumeMeasure hg) +
            eLpNorm (covectorLength g q) 2 (volumeMeasure hg)) ^ (1/2:ℝ))) ∧
    (∀ (u h : M → ℝ) (q : Covector M), WeakDifferential hg univ u q →
      MemLp u 6 (volumeMeasure hg) → MemLp (covectorLength g q) 2 (volumeMeasure hg) →
      MemLp h (6/5) (volumeMeasure hg) →
      (∀ φ : M → ℝ, Green.Test univ ∞ φ →
        ∫ x, pair g q (mvfderiv I φ) x ∂volumeMeasure hg =
          -∫ x, h x * φ x ∂volumeMeasure hg) →
      ∫ x, covectorLength g q x ^ 2 ∂volumeMeasure hg =
        -∫ x, u x * h x ∂volumeMeasure hg) := by
  refine ⟨fun p hp u q hu hq => ?_,fun V q hu h₆ hq => ?_,fun F u q r hu hr h₆ hq hd => ?_,
    fun u h q hu h₆ h₂ hh he => energy_identity z hΛ hc hu h₆ h₂ hh he⟩
  · obtain ⟨h₁,h₃⟩ := exponent_range hp
    obtain ⟨c,hm,hb⟩ := leaf_normalized z hΛ hc h₁ h₃ hu hq
    have hr : 1 ≤ ENNReal.ofReal (gain p) :=
      ENNReal.one_le_ofReal.mpr (by linarith [(gain_range h₁ h₃).1])
    refine ⟨c,hm,fun d hd => leaf_constant_unique z hΛ hc hr ENNReal.ofReal_ne_top hd hm,
      hb.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _),fun s hs ht hu =>
        leaf_constant_zero z hΛ hc hs ht hr ENNReal.ofReal_ne_top hu hm⟩
    exact (mul_le_mul_of_nonneg_left (gainCost_le hp) (by positivity)).trans (gain_le hΛ)
  · have hb := (leaf_supremum z hΛ hc hu h₆ hq).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (sup_le hΛ)) _)
    exact ⟨hb,hb.trans (mul_le_mul_right (mean_le _ _) _)⟩
  · exact (leaf_second z F hΛ hc hu hr h₆ hq hd).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (second_le hΛ)) _)

end Curvature.LeafInverse
