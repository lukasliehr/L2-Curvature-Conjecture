import Curvature.Hilbert.EndCutoffs.Local

/-!
# Scalar cutoffs on a finite family of ends

Lemma 6.23 (`st:fm006-2:end-cutoffs`). The full coordinate
differential is a multiple of the radial vector. Inverse metric
comparison therefore costs exactly the square root of the
comparison constant.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Hilbert
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

namespace ControlledEnds
open Einstein.Weights (radial radial_fderiv)
open EndProfile (speed)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {n : ℕ} {R₀ Λ R : ℝ} (A : ControlledEnds hg n R₀ Λ)
    {χ : ℝ → ℝ}

theorem cutoff_entries (h : EndProfile χ) (hR : 2*R₀ ≤ R) (i : Fin n) {y : X}
    (hy : y ∈ (A.chart i).target) :
    Green.entries (A.chart i) (mvfderiv I (A.cutoff χ R)) y =
      (deriv χ (‖y‖ / R) / (R * ‖y‖)) • y := by
  let c := A.chart i
  have hn : y ≠ 0 := norm_pos_iff.mp
    ((zero_lt_one.trans_le A.radius).trans ((A.mem_target i).mp hy))
  have he : A.cutoff χ R ∘ c.symm =ᶠ[𝓝 y] radial χ R := by
    filter_upwards [c.open_target.eventually_mem hy] with z hz
    change A.cutoff χ R (c.symm z) = _
    rw [A.on_end χ R i (c.map_target hz),show A.chart i (c.symm z) = z from c.right_inv hz]
    rfl
  have hd := mfderiv_comp y
    ((A.cutoff_smooth h hR).mdifferentiable (by simp) (c.symm y))
    ((contMDiffAt_symm_of_mem_maximalAtlas (A.atlas i) hy).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,he.fderiv_eq (𝕜 := ℝ),
    radial_fderiv (h.smooth.differentiable (by simp)) R hn] at hd
  ext j
  have hh := DFunLike.congr_fun hd.symm (Sobolev.axis j)
  refine hh.trans ?_
  change (deriv χ (‖y‖ / R) / (R * ‖y‖)) * inner ℝ y (Sobolev.axis j) =
    (deriv χ (‖y‖ / R) / (R * ‖y‖)) * y j
  simp [Sobolev.axis,EuclideanSpace.inner_single_right]

theorem cutoff_covector (h : EndProfile χ) (hR : 2*R₀ ≤ R) (p : M) :
    covectorLength g (mvfderiv I (A.cutoff χ R)) p ≤ √Λ * speed χ / R := by
  have hr : 0 < R := by linarith [A.radius]
  by_cases hu : ∃ i, p ∈ (A.chart i).source
  · obtain ⟨i,hi⟩ := hu
    let y := A.chart i p
    have hy := (A.chart i).map_source hi
    have hn : y ≠ 0 := norm_pos_iff.mp
      ((zero_lt_one.trans_le A.radius).trans ((A.mem_target i).mp hy))
    have hh := ((A.comparison i).covector hg (A.atlas i)
      (mem_image_of_mem (A.chart i) hi) (mvfderiv I (A.cutoff χ R))).2
    rw [(A.chart i).left_inv hi,A.cutoff_entries h hR i hy] at hh
    have he : ‖(deriv χ (‖y‖ / R) / (R * ‖y‖)) • y‖ ≤ speed χ / R := by
      have hd := h.radial_derivative hr hn
      rw [radial_fderiv (h.smooth.differentiable (by simp)) R hn,norm_smul,
        innerSL_apply_norm] at hd
      rwa [norm_smul]
    rw [mul_div_assoc]
    refine le_of_sq_le_sq (hh.trans ?_) (mul_nonneg (Real.sqrt_nonneg _)
      (div_nonneg h.speed_nonneg hr.le))
    rw [mul_pow,Real.sq_sqrt (zero_le_one.trans A.one)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2)
      (zero_le_one.trans A.one)
  · have he : mvfderiv I (A.cutoff χ R) p = 0 :=
      ((A.one_near h hR hu).mfderiv_eq («I» := I) (I' := ℝ₀)).trans
        (mvfderiv_const («I» := I) (1:ℝ))
    rw [covectorLength,he,zero_apply,Real.sqrt_zero]
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) h.speed_nonneg) hr.le

theorem cutoff_gradient (h : EndProfile χ) (hR : 2*R₀ ≤ R) (p : M) :
    √(g p (gradient I g (A.cutoff χ R) p) (gradient I g (A.cutoff χ R) p)) ≤
      √Λ * speed χ / R := by
  rw [hg.toSmoothMetric.gradient_pairing]
  exact A.cutoff_covector h hR p

theorem end_cutoffs (h : EndProfile χ) :
    (∀ R, 2*R₀ ≤ R →
      ContMDiff I ℝ₀ ∞ (A.cutoff χ R) ∧ HasCompactSupport (A.cutoff χ R) ∧
      (∀ p, A.cutoff χ R p ∈ Icc (0:ℝ) 1) ∧
      (∀ p, covectorLength g (mvfderiv I (A.cutoff χ R)) p ≤ √Λ * speed χ / R)) ∧
    ∀ p, ∀ᶠ R : ℝ in atTop, A.cutoff χ R p = 1 :=
  ⟨fun R hR => ⟨A.cutoff_smooth h hR,A.cutoff_compact h hR,A.cutoff_range h R,
    A.cutoff_covector h hR⟩,A.cutoff_eventually h⟩

end ControlledEnds
end Curvature.Hilbert
