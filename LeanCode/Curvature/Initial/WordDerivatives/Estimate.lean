import Curvature.Initial.WordDerivatives.Basic

/-!
# Combining the two terms in a spatial derivative
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real InnerProductSpace ContDiff Manifold
noncomputable section

namespace Curvature.Initial.WordDerivatives
open Angular (Sphere Space)
open ScalarAssembly
open Inversion (Seed Sign p)
open Parabolic.Graph (Field)
open Bounds (D Bounded)
open ScalarSigns (timesRadius)
open Differentiate (leading partialX rate normalization)

local notation "M" => ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)

variable {g : Field} {u : Seed} {R₀ : ℝ} (a : Phase g u R₀) (σ : Sign)
    {b : Space × Sphere → ℂ} {A G P₀ : ℝ}

theorem from_leaf (hb : Bounded b) (hs : ContMDiff M 𝓘(ℝ,ℂ) ∞ b)
    (hq : ∀ j, Bounded (leading (p u σ) b j)) (hd : ∀ j, Bounded (partialX j b))
    (hA : 0 ≤ A) (hG : 0 ≤ G) (ha : a.densitySup σ ≤ ENNReal.ofReal A)
    (hg : ∀ j, a.leafSup σ (partialX j b) univ ≤ ENNReal.ofReal G)
    (h : D) (hm : MemLp (a.T σ hb h) 2 volume) (hP : 0 ≤ P₀)
    (hlead : ∀ j, extended (a.T σ (hq j) (timesRadius h)) ≤
      ENNReal.ofReal P₀ * ‖(timesRadius h).val‖ₑ) :
    Bound (a.T σ hb h)
      (√3 * (P₀ + √(8*π^2 * normalization^2 * A) * G) * ‖(timesRadius h).val‖) := by
  have ht (j) := a.leaf_amplitude_bound σ (hd j) hA hG ha (hg j) h
  have h₁ (j) := mem_of_extended ENNReal.ofReal_lt_top (hlead j)
  have h₂ (j) : lpNorm (a.T σ (hq j) (timesRadius h)) 2 volume ≤ P₀ * ‖(timesRadius h).val‖ := by
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top) (hlead j)
    rwa [extended,toReal_eLpNorm (h₁ j).1,ENNReal.toReal_mul,ENNReal.toReal_ofReal hP,
      toReal_enorm] at hh
  rw [mul_assoc (√3)]
  refine of_components hm (rate_weak a σ hb h hs) (fun j => ?_) (by positivity) ?_
  · rw [rate_eq a σ h j (hq j) (hd j)]
    exact ((h₁ j).const_smul Complex.I).add (ht j).1
  intro j
  rw [rate_eq a σ h j (hq j) (hd j),add_mul]
  refine (lpNorm_add_le ((h₁ j).const_smul Complex.I) (by norm_num)).trans
    (add_le_add ?_ (ht j).2)
  rw [lpNorm_const_smul,coe_nnnorm,Complex.norm_I,one_mul]
  exact h₂ j

end Curvature.Initial.WordDerivatives
