import Curvature.FIO.Removal.Testing
import Curvature.FIO.Removal.Tail
import Curvature.FIO.Cubes.Bounded

/-!
# Compact test estimate on the whole frequency space

In `sc:fio:actual-inverse` first cancel the frequencies below the
cutoff, then estimate the remaining pairing by Cauchy–Schwarz.
Density extends the inequality with its unchanged constant.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real InnerProductSpace ContDiff Topology
noncomputable section

namespace Curvature.FIO.Branch.Data
open Initial.Bounds (D)
open Initial.Differentiate (normalization)
open Sobolev (pairing)
open Removal (decay tail holder)

variable (d : Data) (σ : Sign)
    {u : X → ℂ} {C : ℝ} (hc : 0 ≤ C)
    (ht : ∀ (N : Scale) (ξ : X), ‖d.testIntegral σ N u ξ‖ ≤ C * ((1+‖ξ‖)^7)⁻¹)

include ht

theorem test_difference (n : ℕ+) (ξ : X) :
    ‖d.testIntegral σ n u ξ - d.testIntegral σ ⊤ u ξ‖ ≤ 2 * C * decay n ξ := by
  by_cases h : ‖ξ‖ ≤ (n:ℝ)
  · rw [decay,if_pos h,d.test_low σ n u h,sub_self,norm_zero,mul_zero]
  rw [decay,if_neg h,two_mul,add_mul]
  exact (norm_sub_le ..).trans (add_le_add (ht _ _) (ht _ _))

include hc

theorem test_core (hu : Continuous u) (hk : HasCompactSupport u)
    {v : Scalar} (hv : ⇑v =ᵐ[volume] u) (n : ℕ+) (f : D) :
    ‖pairing ℂ (d.regularized σ n f - d.regularized σ ⊤ f) v‖ ≤
      ‖normalization‖ * (2*C) * tail n * ‖f.val‖ := by
  obtain ⟨hi,he⟩ := d.test_pair σ n f hu hk hv
  obtain ⟨hi',he'⟩ := d.test_pair σ ⊤ f hu hk hv
  have hp : pairing ℂ (d.regularized σ n f - d.regularized σ ⊤ f) v =
      pairing ℂ (d.regularized σ n f) v - pairing ℂ (d.regularized σ ⊤ f) v :=
    inner_sub_right ..
  rw [hp,he,he',← mul_sub,← integral_sub hi hi',norm_mul,Complex.norm_real]
  obtain ⟨hh,hb⟩ := holder n f.val
  rw [mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_integral_le_of_norm_le (hh.const_mul (2*C)) (.of_forall fun ξ => ?_)).trans ?_
  · rw [← sub_mul,norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (d.test_difference σ ht n ξ) (norm_nonneg _)
  rw [integral_const_mul]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*C)

theorem test_all (hu : Continuous u) (hk : HasCompactSupport u)
    {v : Scalar} (hv : ⇑v =ᵐ[volume] u)
    (he : ∀ (N : Scale) (f : D), d.extension σ N f.val = d.regularized σ N f)
    (n : ℕ+) (f : Scalar) :
    ‖pairing ℂ (d.extension σ n f - d.extension σ ⊤ f) v‖ ≤
      ‖normalization‖ * (2*C) * tail n * ‖f‖ := by
  refine Cubes.domain_dense.induction_on f
    (isClosed_le (Continuous.norm (continuous_const.inner (𝕜 := ℂ)
      ((d.extension σ n).continuous.sub (d.extension σ ⊤).continuous)))
      (continuous_const.mul continuous_norm)) ?_
  intro a
  change ‖pairing ℂ (d.extension σ n a.val - d.extension σ ⊤ a.val) v‖ ≤ _
  rw [he,he]
  exact d.test_core σ hc ht hu hk hv n a

end Curvature.FIO.Branch.Data
