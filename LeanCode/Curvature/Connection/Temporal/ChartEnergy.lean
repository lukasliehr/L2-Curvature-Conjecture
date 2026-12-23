import Curvature.Connection.Temporal.EnergyTest
import Curvature.Connection.Temporal.LeafEquation
import Curvature.Elliptic.ScalarChart.Classical

/-!
# Two energy tests in a comparable chart

Lemma `st:fd038-1:energy`. The weak equation `Δ_g u = f` reads `∫ (q Du)·Dv = -∫ ρ f v` on compact
smooth tests. The test with `u` itself and the Sobolev inequality give the first bound, and the
damped power test gives the bound in `L⁴`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Connection.Temporal.ChartEnergy

open Harmonic (X)
open Sobolev (classicalGradient S₃ S₃_pos)
open Elliptic.ScalarChart (Metric Weak upper lower_pos densityBound densityBound_pos)

local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "ρ" => Elliptic.ScalarChart.ρ
local notation "q" => Elliptic.ScalarChart.q
local notation "ℓ₀" => Elliptic.ScalarChart.lower

variable {γ : X → Mat₃} (hg : Metric γ) {u f : X → ℝ}
include hg

/-- Multiplication by the density. -/
theorem density_mul {p : ℝ≥0∞} (hf : MemLp f p volume) :
    MemLp (fun x => ρ γ x * f x) p volume ∧
      eLpNorm (fun x => ρ γ x * f x) p volume ≤
        ENNReal.ofReal densityBound * eLpNorm f p volume := by
  have h (x : X) : ‖ρ γ x * f x‖ ≤ densityBound * ‖f x‖ := by
    rw [norm_mul,Real.norm_of_nonneg (hg.density_pos x).le]
    exact mul_le_mul_of_nonneg_right (hg.bounds_q x).2.1 (norm_nonneg _)
  have hb := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume) (.of_forall h) p
  exact ⟨⟨hg.density_smooth.continuous.aestronglyMeasurable.mul hf.1,
    hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩,hb⟩

/-- The weak equation in a comparable chart in the form used by the energy tests. -/
theorem tested (hu : ContDiff ℝ ∞ u) (u₆ : MemLp u 6 volume)
    (u₂ : MemLp (classicalGradient u) 2 volume) (hw : Weak γ u f) (hf : MemLp f (6/5) volume) :
    EnergyTest.Tested ℓ₀ upper (q γ) u fun x => ρ γ x * f x where
  pos := lower_pos
  measurable i j := (Continuous.matrix_elem hg.q_smooth.continuous i j).measurable
  lower x v := by
    have h := ((hg.bounds_q x).2.2.1 v).1
    have he : ⟪euclideanOperator (q γ x) v,v⟫ = v.ofLp ⬝ᵥ (q γ x).mulVec v.ofLp := by
      rw [euclideanOperator_apply,PiLp.inner_apply,dotProduct]
      exact Finset.sum_congr rfl fun i _ => rfl
    rwa [he]
  upper x := (hg.bounds_q x).2.2.2
  smooth := hu
  six := u₆
  two := u₂
  source := (density_mul hg hf).1
  weak v hv hc := (Elliptic.ScalarChart.weak_tests_iff
    (EnergyTest.smooth_weakGradient hu) hw.1).mp hw ⟨v,hv,hc,subset_univ _⟩

omit hg in
/-- **Lemma `st:fd038-1:energy`.** The constant is absolute and all norms use `dx`. -/
theorem chart_energy : ∃ C : ℝ, 0 < C ∧ ∀ (γ : X → Mat₃) (u f : X → ℝ), Metric γ →
    ContDiff ℝ ∞ u → MemLp u 6 volume → MemLp (classicalGradient u) 2 volume → Weak γ u f →
    MemLp f (6/5) volume →
      eLpNorm u 6 volume + eLpNorm (classicalGradient u) 2 volume ≤
        ENNReal.ofReal C * eLpNorm f (6/5) volume ∧
      (MemLp f (12/11) volume →
        eLpNorm u 4 volume ≤ ENNReal.ofReal C * eLpNorm f (12/11) volume) := by
  have hS := S₃_pos
  have hD := densityBound_pos
  have hl := lower_pos
  let c := (S₃ + 1) * (ℓ₀⁻¹ * (S₃ * densityBound))
  refine ⟨max c (EnergyTest.testBound ℓ₀ * densityBound),
    lt_max_of_lt_left (by positivity),fun γ u f hg hu u₆ u₂ hw hf => ⟨?_,fun hf' => ?_⟩⟩
  · have hT := tested hg hu u₆ u₂ hw hf
    obtain ⟨h₁,h₂⟩ := LeafEquation.energy_bound (F := fun _ => 0) (f := fun x => -(ρ γ x * f x))
      hl hg.q_smooth.continuous hT.lower hT.upper hu u₆ u₂ MemLp.zero' (density_mul hg hf).1.neg
      fun v hv hc => by
        simp only [add_zero,neg_mul,integral_neg]
        exact hT.weak v hv hc
    rw [eLpNorm_zero',zero_add,show (fun x => -(ρ γ x * f x)) = -fun x => ρ γ x * f x from rfl,
      eLpNorm_neg] at h₁
    have h₃ : eLpNorm (classicalGradient u) 2 volume ≤
        ENNReal.ofReal (ℓ₀⁻¹ * (S₃ * densityBound)) * eLpNorm f (6/5) volume := by
      have h := mul_le_mul_right (h₁.trans (mul_le_mul_right (density_mul hg hf).2 _))
        (ENNReal.ofReal ℓ₀⁻¹)
      rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hl.ne',
        ENNReal.ofReal_one,one_mul] at h
      refine h.trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hS.le]
      ring
    calc _ ≤ (ENNReal.ofReal S₃ + 1) * eLpNorm (classicalGradient u) 2 volume :=
          (add_le_add_left h₂ _).trans_eq (by ring)
      _ ≤ ENNReal.ofReal (S₃ + 1) * (ENNReal.ofReal (ℓ₀⁻¹ * (S₃ * densityBound)) *
          eLpNorm f (6/5) volume) := by
        refine mul_le_mul' (le_of_eq ?_) h₃
        rw [ENNReal.ofReal_add hS.le zero_le_one,ENNReal.ofReal_one]
      _ = ENNReal.ofReal c * eLpNorm f (6/5) volume := by
        rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
  · have h := EnergyTest.exterior_paths (tested hg hu u₆ u₂ hw hf) (.inl ⟨rfl,rfl,rfl⟩)
      (density_mul hg hf').1
    have hc : 0 ≤ EnergyTest.testBound ℓ₀ := by
      unfold EnergyTest.testBound
      positivity
    refine (le_self_add.trans h).trans ((mul_le_mul_right (density_mul hg hf').2 _).trans ?_)
    rw [← mul_assoc,← ENNReal.ofReal_mul hc]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _

end Curvature.Connection.Temporal.ChartEnergy
