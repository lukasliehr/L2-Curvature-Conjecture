import Curvature.Green.Conventions.Volume
import Curvature.Green.Energy
import Curvature.Green.Inverse
import Curvature.Green.Truncation.Cap
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Pointwise bounds by testing the Green inverse

For `st:global-maximal:lapse-W2`, the weak equation followed by
integration by parts gives an average of a compact smooth test.
A strict violation of a uniform bound persists on a nonempty open
superlevel set. Normalize its indicator to obtain a source of mass one.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green.LogLapse
open Hilbert.ManifoldEnergy
open Harmonic (X volumeMeasure laplacian)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} {hg : IsRiemannian I g} {S C : ℝ} {v : M → ℝ}

theorem green_test (h : SobolevBound hg S) (f : Source hg)
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hc : HasCompactSupport v) :
    Integrable (fun x => f x * v x) (volumeMeasure hg) ∧
    Integrable (fun x => (inverse h f).value x * laplacian hg v x) (volumeMeasure hg) ∧
    (∫ x, f x * v x ∂volumeMeasure hg) =
      -(∫ x, (inverse h f).value x * laplacian hg v x ∂volumeMeasure hg) := by
  let t : tests M := ⟨v,hv,hc⟩
  have hf := (rhs_pair h f (Energy.test h t) EventuallyEq.rfl (Energy.test_value h t).symm).1
  obtain ⟨_,hi,he⟩ := Energy.parts h (inverse h f) (Energy.test_compact_covector t)
  exact ⟨hf,hi,(inverse_test h f t).symm.trans he⟩

omit [T2Space M] in
private theorem normalized_indicator [IsFiniteMeasure (volumeMeasure hg)]
    {U : Set M} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ f : Source hg, UnitSource f ∧ ∀ᵐ x ∂volumeMeasure hg, x ∉ U → f x = 0 := by
  let μ := volumeMeasure hg
  have hm := ho.measurableSet
  have hp : 0 < μ.real U := ENNReal.toReal_pos
    ((volume_properties hg).2.2.2.1 U ho hne).ne' (measure_ne_top μ U)
  let a := (μ.real U)⁻¹
  let q := U.indicator (fun _ => a)
  have hq : MemLp q (6/5) μ := (memLp_const a).indicator hm
  let f : Source hg := hq.toLp q
  have hf : ⇑f =ᵐ[μ] q := hq.coeFn_toLp
  refine ⟨f,⟨?_,?_,?_⟩,?_⟩
  · filter_upwards [hf] with x hx
    rw [hx]
    exact indicator_nonneg (fun _ _ => (inv_pos.mpr hp).le) _
  · exact ((integrable_const a).indicator hm).congr hf.symm
  · rw [integral_congr_ae hf,show q = _ from rfl,integral_indicator_const a hm,smul_eq_mul]
    exact mul_inv_cancel₀ hp.ne'
  · filter_upwards [hf] with x hx using fun hy => hx.trans (indicator_of_notMem hy _)

theorem green_pointwise (h : SobolevBound hg S) [IsFiniteMeasure (volumeMeasure hg)]
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hc : HasCompactSupport v)
    (hb : ∀ f : Source hg, UnitSource f →
      -(∫ x, (inverse h f).value x * laplacian hg v x ∂volumeMeasure hg) ≤ C)
    (x : M) : v x ≤ C := by
  by_contra! hlt
  obtain ⟨b,hb₁,hb₂⟩ := exists_between hlt
  obtain ⟨f,hf,hs⟩ := normalized_indicator (hg := hg) (U := {y | b < v y})
    (isOpen_lt continuous_const hv.continuous) ⟨x,hb₂⟩
  obtain ⟨hi,_,he⟩ := green_test h f hv hc
  have hle : (∫ y, f y * b ∂volumeMeasure hg) ≤ ∫ y, f y * v y ∂volumeMeasure hg := by
    refine integral_mono_ae (hf.integrable.mul_const b) hi ?_
    filter_upwards [hs,hf.nonnegative] with y hy hn
    by_cases hz : b < v y
    · exact mul_le_mul_of_nonneg_left hz.le hn
    · simp [hy hz]
  rw [integral_mul_const,hf.mass,one_mul] at hle
  exact hb₁.not_ge (hle.trans (he.trans_le (hb f hf)))

end Curvature.Green.LogLapse
