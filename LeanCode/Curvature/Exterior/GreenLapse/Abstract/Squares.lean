import Curvature.Exterior.GreenLapse.Abstract.Basic

/-!
# A pointwise estimate for two localized energy tests

For `st:fd094-1:green-lapse`, subtract the two tests with χ and
both tests with θ². Completing the squares controls all first
derivatives of the two unknowns in a single inequality.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.GreenLapse

open Harmonic (X volumeMeasure)
open Hilbert.ManifoldEnergy (tests frame d d_zero)

private theorem local_bound (u v c a : ℝ) (P Q e f : X) (ha : e ≠ 0 → a = 1) :
    ⟪P,c • Q + v • e⟫ - ⟪Q,c • P + u • e⟫ -
      ⟪P,(a*a) • P + u • (a • f + a • f)⟫ -
      ⟪Q,(a*a) • Q + v • (a • f + a • f)⟫ ≤
      (‖e‖^2 / 4 + ‖f‖^2) * (u^2 + v^2) := by
  have he (Y : X) : ⟪Y,e⟫ = a * ⟪Y,e⟫ := by
    by_cases h : e = 0
    · simp [h]
    rw [ha h,one_mul]
  have h₁ := sq_nonneg ‖a • P - ((v/2) • e - u • f)‖
  have h₂ := sq_nonneg ‖a • Q + ((u/2) • e + v • f)‖
  simp only [norm_sub_sq_real,norm_add_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    inner_add_right,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq] at h₁ h₂ ⊢
  rw [real_inner_comm Q P,he P,he Q]
  linarith only [h₁,h₂]

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [SecondCountableTopology M] {g : BilinearField I M} {hg : IsRiemannian I g}
    {D : Set M} {r K : ℝ} {χ θ : tests M}

theorem Cutoffs.pointwise (hc : Cutoffs hg D r K χ θ) (x : M) (u v : ℝ) (P Q : X) :
    let c := χ.val x
    let a := θ.val x
    let e := d hg (frame hg) χ.val x
    let f := d hg (frame hg) θ.val x
    ⟪P,c • Q + v • e⟫ - ⟪Q,c • P + u • e⟫ -
      ⟪P,(a*a) • P + u • (a • f + a • f)⟫ -
      ⟪Q,(a*a) • Q + v • (a • f + a • f)⟫ ≤
      2 * (K/r)^2 * D.indicator (fun _ => u^2 + v^2) x := by
  intro c a e f
  have he : ‖e‖ = hg.differentialNorm χ.val x := Green.LapseEnergy.norm_d hg _ _ _
  have hf : ‖f‖ = hg.differentialNorm θ.val x := Green.LapseEnergy.norm_d hg _ _ _
  refine (local_bound u v c a P Q e f (fun h => hc.transition _ ?_)).trans ?_
  · rw [← he]
    exact norm_ne_zero_iff.mpr h
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [pow_le_pow_left₀ (norm_nonneg e) (he.trans_le (hc.boundχ x)) 2,
      pow_le_pow_left₀ (norm_nonneg f) (hf.trans_le (hc.boundθ x)) 2, sq_nonneg (K/r)]
  have he' : e = 0 := d_zero hg _ (fun h => hx (hc.supportχ h))
  have hf' : f = 0 := d_zero hg _ (fun h => hx (hc.supportθ h))
  simp [he',hf',hx]

end Curvature.Exterior.GreenLapse
