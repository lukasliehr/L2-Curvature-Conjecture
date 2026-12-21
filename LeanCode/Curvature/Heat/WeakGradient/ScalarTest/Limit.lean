import Curvature.Heat.WeakGradient.Measure
import Curvature.Measure.Mollifier.Convergence
import Curvature.Measure.Mollifier.Weak
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Scalar regularization and bounded multipliers

Part 5, Lemma 22.11(5) (`st:heat-a:form-domain`). Mollifying a scalar
and both weak derivatives at the same scales suffices. In the application,
compact support comes from the fixed bundle test multiplying the scalar.
-/

open Filter MeasureTheory
open scoped ENNReal Topology ContDiff

namespace Curvature.Heat.Plane.BundleData.ScalarTest

open Sobolev

/-- Global approximation with a common sequence of smooth scalars. -/
theorem regularize {f : X → ℂ} {g : Fin 2 → X → ℂ}
    (hf : MemLp f 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hw : ∀ i, HasWeakDeriv volume ⊤ [axis i] f (g i)) :
    ∃ φ : ℕ → X → ℂ, (∀ n, ContDiff ℝ ∞ (φ n)) ∧
      Tendsto (fun n => eLpNorm (φ n - f) 2 volume) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (directional [axis i] (φ n) - g i) 2 volume)
        atTop (𝓝 0) := by
  obtain ⟨ρ, -⟩ := exists_unit_mollifier (V := X)
  have hr (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  refine ⟨fun n => ρ.convolve (hr n) f,
    fun n => ρ.contDiff_convolve (hr n) (hf.locallyIntegrable (by norm_num)),
    ρ.tendsto_convolve (by norm_num) (by simp) hf hr tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  intro i
  have he (n : ℕ) : directional [axis i] (ρ.convolve (hr n) f) = ρ.convolve (hr n) (g i) :=
    funext (ρ.weak_derivative_global (hr n) (hw i))
  simp_rw [he]
  exact ρ.tendsto_convolve (by norm_num) (by simp) (hg i) hr tendsto_one_div_add_atTop_nhds_zero_nat

/-- Multiplication by a fixed essentially bounded field transfers convergence
from ordinary area to the comparable metric area. The sequence of classes
can use any representatives of the prescribed products. -/
theorem multiplier_limit {c : ℝ} (P : Comparable c)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {A : X → V}
    (hA : MemLp A ∞ P.μ) {f : X → ℂ} (hf : MemLp f 2 volume)
    {φ : ℕ → X → ℂ} (hφ : ∀ n, Continuous (φ n))
    (ht : Tendsto (fun n => eLpNorm (φ n - f) 2 volume) atTop (𝓝 0))
    (v : ℕ → Lp V 2 P.μ) (hv : ∀ n, ⇑(v n) =ᵐ[P.μ] fun x => φ n x • A x) :
    ∃ w : Lp V 2 P.μ, ⇑w =ᵐ[P.μ] (fun x => f x • A x) ∧ Tendsto v atTop (𝓝 w) := by
  have hf' := P.memLp_iff.mpr hf
  have hm : MemLp (f • A) 2 P.μ := hA.smul hf'
  refine ⟨hm.toLp _, hm.coeFn_toLp, (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ hm).mpr ?_⟩
  have hc : ENNReal.ofReal c ^ (1 / (2 : ℝ≥0∞)).toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  have h := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul ht (.inr hc))
    (.inr hA.eLpNorm_ne_top)
  rw [mul_zero, zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) ?_
  intro n
  have he : ⇑(v n) - f • A =ᵐ[P.μ] (φ n - f) • A := by
    filter_upwards [hv n] with x hx
    change v n x - f x • A x = (φ n x - f x) • A x
    rw [hx, sub_smul]
  dsimp only
  rw [eLpNorm_congr_ae he]
  exact (eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top 2 A
    ((hφ n).aestronglyMeasurable.sub hf'.1)).trans
      (mul_le_mul_left (eLpNorm_le_of_measure_le_smul P.le_volume) _)

end Curvature.Heat.Plane.BundleData.ScalarTest
