import Curvature.DivCurl.CompletedVolume
import Curvature.DivCurl.Differential
import Curvature.Measure.Divergence
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Compact weights in the div–curl estimate

Part 20, Corollary 135.9 (`lem:divcurl:spacetime`). Finiteness of all
four weighted norms precedes the comparison of their real values. The
test `ψ²` in the divergence identity uses the same completed volume.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal Manifold ContDiff Topology

namespace Curvature.DivCurl

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField 𝓘(ℝ, E) M} (hg : IsRiemannian 𝓘(ℝ, E) g)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)
    {ψ dψ K G R : M → ℝ}
local notation "I" => 𝓘(ℝ, E)

/-- Compact support on the Borel space supplies every finite norm, as
well as the essential supremum, after completion. -/
theorem compact_memLp {u : M → ℝ} (p : ℝ≥0∞) (hu : Continuous u) (hs : HasCompactSupport u) :
    MemLp (α := hg.spatialSpace b) u p (hg.spatialVolume b) := by
  haveI := (hg.volumeMeasure_properties b).1
  have h : MemLp u p (hg.volumeMeasure b) := hu.memLp_of_hasCompactSupport hs
  exact h.comp_measurePreserving (hg.spatialVolume_preserving b)

theorem weighted_memLp {u : M → ℝ} (hu : Continuous u)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    MemLp (α := hg.spatialSpace b) (fun p ↦ ψ p * u p) 2 (hg.spatialVolume b) :=
  compact_memLp hg b _ (hψ.mul hu) (hc.mul_right (f' := u))

theorem compact_weighted_norms (hK : Continuous K) (hG : Continuous G) (hR : Continuous R)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hd : Continuous dψ) (hdc : HasCompactSupport dψ) :
    MemLp (α := hg.spatialSpace b) (fun x ↦ ψ x * G x) 2 (hg.spatialVolume b) ∧
    MemLp (α := hg.spatialSpace b) (fun x ↦ ψ x * K x ^ 2) 2 (hg.spatialVolume b) ∧
    MemLp (α := hg.spatialSpace b) (fun x ↦ ψ x * R x) 2 (hg.spatialVolume b) ∧
    MemLp (α := hg.spatialSpace b) (fun x ↦ dψ x * K x) 2 (hg.spatialVolume b) :=
  ⟨weighted_memLp hg b hG hψ hψc, weighted_memLp hg b (hK.pow 2) hψ hψc,
    weighted_memLp hg b hR hψ hψc, weighted_memLp hg b hK hd hdc⟩

/-- All four terms of the estimate are finite for the given C¹ test. -/
theorem compact_weighted_fields (hK : Continuous K) (hG : Continuous G) (hR : Continuous R)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) 1 ψ) (hc : HasCompactSupport ψ) :
    MemLp (α := hg.spatialSpace b) (fun x ↦ ψ x * G x) 2 (hg.spatialVolume b) ∧
    MemLp (α := hg.spatialSpace b) (fun x ↦ ψ x * K x ^ 2) 2 (hg.spatialVolume b) ∧
    MemLp (α := hg.spatialSpace b) (fun x ↦ ψ x * R x) 2 (hg.spatialVolume b) ∧
    MemLp (α := hg.spatialSpace b) (fun x ↦ hg.differentialNorm ψ x * K x) 2 (hg.spatialVolume b) :=
  compact_weighted_norms hg b hK hG hR hψ.continuous hc
    (hg.continuous_differentialNorm hψ) (hg.differentialNorm_compactSupport hc)

theorem square_test_parts [T2Space M] {V : ∀ p : M, TangentSpace I p}
    (hV : ContMDiff I (I).tangent 1 (T% V)) (hψ : ContMDiff I 𝓘(ℝ, ℝ) 1 ψ)
    (hc : HasCompactSupport ψ) :
    Integrable (α := hg.spatialSpace b) (fun p ↦ ψ p ^ 2 * hg.divergence V p)
      (hg.spatialVolume b) ∧
    Integrable (α := hg.spatialSpace b) (fun p ↦ ψ p * mvfderiv I ψ p (V p))
      (hg.spatialVolume b) ∧
    (∫ p, ψ p ^ 2 * hg.divergence V p ∂hg.spatialVolume b) =
      -2 * ∫ p, ψ p * mvfderiv I ψ p (V p) ∂hg.spatialVolume b := by
  have hcomp : IsCompact (tsupport (ψ * ψ) ∩ vectorSupport V) :=
    (hc.mul_right (f' := ψ)).inter_right isClosed_closure
  obtain ⟨hi, _, he⟩ := hg.global_parts b hV (hψ.mul hψ) hcomp
  have heq : (fun p ↦ mvfderiv I (ψ * ψ) p (V p)) =
      (fun p ↦ 2 * (ψ p * mvfderiv I ψ p (V p))) := by
    funext p
    have hd := (hψ p).mdifferentiableAt one_ne_zero
    rw [mvfderiv_mul hd hd]
    simp [two_mul]
  haveI := (hg.volumeMeasure_properties b).1
  have hj : Integrable (fun p ↦ ψ p * mvfderiv I ψ p (V p)) (hg.volumeMeasure b) :=
    (hψ.continuous.mul (vector_action_continuous hV hψ)).integrable_of_hasCompactSupport
      (hc.mul_right (f' := fun p ↦ mvfderiv I ψ p (V p)))
  refine ⟨(hg.integrable_spatialVolume_iff b).mpr (by simpa only [sq, Pi.mul_apply] using! hi),
    (hg.integrable_spatialVolume_iff b).mpr hj, ?_⟩
  rw [heq, integral_const_mul] at he
  rw [hg.integral_spatialVolume b (fun p ↦ ψ p ^ 2 * hg.divergence V p),
    hg.integral_spatialVolume b (fun p ↦ ψ p * mvfderiv I ψ p (V p))]
  simpa only [sq, Pi.mul_apply, neg_mul] using he

end Curvature.DivCurl
