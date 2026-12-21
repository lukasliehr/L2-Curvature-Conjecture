import Curvature.Green.Comparison.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Length of piecewise smooth curves in coordinates

Part 3, `st:green:conventions` (5). Off the finite subdivision the
ordinary chart derivative has the prescribed norm. At the cuts the
value assigned to this norm has no effect on the integral.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix Real RealInnerProductSpace
noncomputable section

namespace Curvature.Green

open Atlas
open Harmonic (X metricMatrix volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    {g : BilinearField I M} {χ : OpenPartialHomeomorph M X} {E : Set M} {Λ : ℝ}


open IsRiemannian (Admissible)

variable {x z : M}

def coordinateLength (χ : OpenPartialHomeomorph M X) (P : Admissible X x z) : ℝ :=
  ∫ t in Icc (0:ℝ) 1, ‖deriv (χ ∘ P.curve) t‖

theorem admissible_differentiable_ae (P : Admissible X x z) :
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1), MDifferentiableAt 𝓘(ℝ) I P.curve t := by
  have hc : ∀ᵐ t : ℝ ∂volume, t ∉ P.cuts := by
    rw [ae_iff]
    simpa using P.cuts.finite_toSet.countable.measure_zero volume
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hc] with t ht h
  have hn (i) (hi : i ≤ P.n) : t ≠ P.cut i := fun he => h (he ▸
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi)))
  have aux (i) (hi : i ≤ P.n) (hlt : t ≤ P.cut i) :
      MDifferentiableAt 𝓘(ℝ) I P.curve t := by
    induction i with
    | zero => exact (hn 0 hi (hlt.antisymm (P.first.trans_le ht.1))).elim
    | succ i ih =>
      rcases le_or_gt t (P.cut i) with hle|hgt
      · exact ih (Nat.le_of_succ_le hi) hle
      exact ((P.smooth i hi).contMDiffAt
        (Icc_mem_nhds hgt (hlt.lt_of_ne (hn _ hi)))).mdifferentiableAt one_ne_zero
  exact aux P.n le_rfl (P.last ▸ ht.2)

namespace Comparison

variable [IsManifold I ∞ M] (h : Comparison g χ E Λ)
    (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (P : Admissible X x z) (hp : MapsTo P.curve (Icc 0 1) E)

include h hg hχ

theorem speed {γ : ℝ → M} {t : ℝ} (ht : γ t ∈ E)
    (hd : MDifferentiableAt 𝓘(ℝ) I γ t) :
    (√Λ)⁻¹ * ‖deriv (χ ∘ γ) t‖ ≤ hg.speed γ t ∧
      hg.speed γ t ≤ √Λ * ‖deriv (χ ∘ γ) t‖ := by
  let v := mfderiv 𝓘(ℝ) I γ t 1
  have hs := h.source ht
  have he : deriv (χ ∘ γ) t = differential hχ hs v := by
    have H := mfderiv_comp t ((contMDiffAt_of_mem_maximalAtlas hχ hs).mdifferentiableAt (by simp)) hd
    rw [mfderiv_eq_fderiv] at H
    exact DFunLike.congr_fun H 1
  have hb := h.bound _ (mem_image_of_mem χ ht) (differential hχ hs v)
  rw [coefficients_apply hχ hs,ContinuousLinearEquiv.symm_apply_apply] at hb
  rw [he,hg.speed_eq]
  simpa only [Real.sqrt_mul (inv_nonneg.mpr h.positive.le),Real.sqrt_mul h.positive.le,
    Real.sqrt_inv,Real.sqrt_sq (norm_nonneg _)] using
    And.intro (Real.sqrt_le_sqrt hb.1) (Real.sqrt_le_sqrt hb.2)

include hp

theorem speed_ae : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1),
    (√Λ)⁻¹ * ‖deriv (χ ∘ P.curve) t‖ ≤ hg.speed P.curve t ∧
      hg.speed P.curve t ≤ √Λ * ‖deriv (χ ∘ P.curve) t‖ := by
  filter_upwards [admissible_differentiable_ae P,ae_restrict_mem measurableSet_Icc] with t hd ht
  exact h.speed hg hχ (hp ht) hd

omit h hχ hp in
private theorem integrable_speed : IntegrableOn (hg.speed P.curve) (Icc 0 1) :=
  Integrable.congr (hg.integrableOn_cutSpeed P) (ae_restrict_of_ae (hg.cutSpeed_ae P))

theorem integrable_coordinate_speed :
    IntegrableOn (fun t => ‖deriv (χ ∘ P.curve) t‖) (Icc (0:ℝ) 1) := by
  apply ((integrable_speed hg P).const_mul (√Λ)).mono'
    (measurable_deriv _).norm.aestronglyMeasurable
  filter_upwards [h.speed_ae hg hχ P hp] with t ht
  rw [norm_norm]
  exact (inv_mul_le_iff₀ (Real.sqrt_pos.mpr h.positive)).mp ht.1

theorem length :
    Λ ^ (-(1 / 2 : ℝ)) * coordinateLength χ P ≤ hg.length P ∧
      hg.length P ≤ Λ ^ (1 / 2 : ℝ) * coordinateLength χ P := by
  have hi := h.integrable_coordinate_speed hg hχ P hp
  have hs := integrable_speed hg P
  have hc := h.speed_ae hg hχ P hp
  rw [Real.rpow_neg h.positive.le,← Real.sqrt_eq_rpow,hg.length_eq,coordinateLength,
    ← integral_const_mul,← integral_const_mul]
  exact ⟨integral_mono_ae (hi.const_mul _) hs (hc.mono fun _ h => h.1),
    integral_mono_ae hs (hi.const_mul _) (hc.mono fun _ h => h.2)⟩

end Comparison

end Curvature.Green
