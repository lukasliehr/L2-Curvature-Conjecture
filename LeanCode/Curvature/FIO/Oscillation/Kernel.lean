import Curvature.FIO.Branch.Basic
import Curvature.Calculus.Cutoff

/-!
# Scalar Gram kernel and compact tests

Lemma 26.4 (`fio:oscillation`). Use the two Fourier normalizations
and the positive phase of the first factor. The kernel is extended
by zero on both excluded frequency axes.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.FIO.Branch.Data
open Initial.PhaseExponential (e)
open Initial.Differentiate (normalization)

variable (d : Data) (χ : X → ℝ) (σ : Sign) (N : Scale)

theorem exists_cutoff :
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ ∀ x ∈ d.K, χ x = 1 := by
  obtain ⟨b,hb,hc,_,he,_⟩ := smooth_compact_cutoff isOpen_univ d.compact (subset_univ _)
  exact ⟨b,hb,hc,fun _ hx => he hx⟩

def gram (ξ ζ : X) : ℂ :=
  if ξ = 0 ∨ ζ = 0 then 0 else
    (normalization : ℂ)^2 * ∫ x, (χ x : ℂ) *
      (e (d.Φ σ N x ξ - d.Φ σ N x ζ) - e ⟪x,ξ-ζ⟫)

theorem gram_eq {ξ ζ : X} (hξ : ξ ≠ 0) (hζ : ζ ≠ 0) :
    d.gram χ σ N ξ ζ = (normalization : ℂ)^2 * ∫ x, (χ x : ℂ) *
      (e (d.Φ σ N x ξ - d.Φ σ N x ζ) - e ⟪x,ξ-ζ⟫) :=
  if_neg (not_or.mpr ⟨hξ,hζ⟩)

@[simp] theorem gram_zero_left (ζ : X) : d.gram χ σ N 0 ζ = 0 := if_pos (.inl rfl)
@[simp] theorem gram_zero_right (ξ : X) : d.gram χ σ N ξ 0 = 0 := if_pos (.inr rfl)

def testIntegral (u : X → ℂ) (ξ : X) : ℂ :=
  ∫ x, e (d.Φ σ N x ξ) * star (u x)

end Curvature.FIO.Branch.Data
