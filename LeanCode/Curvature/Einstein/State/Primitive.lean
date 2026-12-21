import Curvature.Einstein.State.Evaluation
import Curvature.Einstein.State.Graph
import Curvature.Einstein.State.Path

/-!
# The oriented integral in every Sobolev order

Definition 27.33. Integrate in each order and use the physical
inclusion to compare all lifts. At order two the bounded evaluation
map identifies the continuous representative with the pointwise
primitive. This argument also applies to every spatial derivative.

See `st:fd029-3:state`.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex Hs L2Class)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {T t : ℝ} {k : ℕ∞} {u : Field V}

local notation "I" => (Icc (-T) T)

theorem integral_derivative {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {w : ℝ → W} (hw : ContinuousOn w I) (ht : t ∈ I) :
    HasDerivWithinAt (fun r => ∫ s in (0:ℝ)..r, w s) (w t) I t := by
  have h0 : (0:ℝ) ∈ I := by constructor <;> linarith [ht.1,ht.2]
  letI : Fact (t ∈ I) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (hw.mono (uIcc_subset_Icc h0 ht)).intervalIntegrable
    (hw.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hw t ht)

theorem integral_regular {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {w : ℝ → W} (hw : ContDiffOn ℝ k w I) (hT : 0 < T) :
    ContDiffOn ℝ (k+1 : ℕ∞) (fun r => ∫ s in (0:ℝ)..r, w s) I := by
  have hu := uniqueDiffOn_Icc (show -T < T by linarith)
  have he := fun t ht => integral_derivative hw.continuousOn (t := t) ht
  change ContDiffOn ℝ ((k : ℕ∞ω)+1) _ _
  rw [contDiffOn_succ_iff_derivWithin hu]
  exact ⟨fun _ ht => (he _ ht).differentiableWithinAt,by simp,
    hw.congr fun t ht => (he _ ht).derivWithin (hu _ ht)⟩

namespace Curve

variable (h : Curve (Icc (-T) T) k u)

def integrated (m : ℕ) (t : ℝ) : Order V m := ∫ s in (0:ℝ)..t, h.atOrder m s

theorem integrated_deriv (m : ℕ) (ht : t ∈ I) :
    HasDerivWithinAt (h.integrated m) (h.atOrder m t) I t :=
  integral_derivative (h.regular m).continuousOn ht

theorem integrable (m : ℕ) (ht : t ∈ I) :
    IntervalIntegrable (h.atOrder m) volume 0 t := by
  have h0 : (0:ℝ) ∈ I := by constructor <;> linarith [ht.1,ht.2]
  exact ((h.regular m).continuousOn.mono (uIcc_subset_Icc h0 ht)).intervalIntegrable

theorem integrated_eq (m n : ℕ) (ht : t ∈ I) :
    Hs.realPhysical (Nat.cast_nonneg m) (h.integrated m t) =
      Hs.realPhysical (Nat.cast_nonneg n) (h.integrated n t) := by
  have h0 : (0:ℝ) ∈ I := by constructor <;> linarith [ht.1,ht.2]
  rw [integrated,integrated,← ContinuousLinearMap.intervalIntegral_comp_comm _ (h.integrable m ht),
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ (h.integrable n ht)]
  apply intervalIntegral.integral_congr
  intro r hr
  have hr' := uIcc_subset_Icc h0 ht hr
  exact Lp.ext ((h.represents m hr').trans (h.represents n hr').symm)

theorem integrated_jet (m : ℕ) (α : MultiIndex 3) (hm : (∑ i, α i) + 2 ≤ m)
    (ht : t ∈ I) (x : Domain) :
    jetMap α m hm (h.integrated m t) x = primitive (jets α u) t x := by
  letI := FiniteDimensional.complete ℝ V
  have h0 : (0:ℝ) ∈ I := by constructor <;> linarith [ht.1,ht.2]
  let P := (BoundedContinuousFunction.evalCLM ℝ x : (Domain →ᵇ V) →L[ℝ] V).comp
    (jetMap (V := V) α m hm)
  change P (h.integrated m t) = _
  rw [integrated,← P.intervalIntegral_comp_comm (h.integrable m ht),primitive]
  exact intervalIntegral.integral_congr fun r hr =>
    congrFun (h.jetMap_eq α m hm (uIcc_subset_Icc h0 ht hr)) x

theorem integrated_value (ht : t ∈ I) :
    Hs.realRepresentative (h.integrated 2 t) = primitive u t := by
  have he : jets 0 u = u := funext fun _ => Mixed.derivs_zero _ _
  have H := h.integrated_jet 2 0 (by simp) ht
  rw [he] at H
  funext x
  simpa only [jetMap_apply,Mixed.derivs_zero] using H x

theorem integrated_repr (m : ℕ) (ht : t ∈ I) :
    (Hs.realPhysical (Nat.cast_nonneg m) (h.integrated m t) : Domain → V)
      =ᵐ[volume] primitive u t := by
  rw [h.integrated_eq m 2 ht,← h.integrated_value ht]
  exact (Hs.realRepresentative_ae (by norm_num) _ _).symm

include h in
theorem integral (hT : 0 < T) : Curve I (k+1) (primitive u) := by
  refine ⟨fun t ht => ?_,fun m => ⟨h.integrated m,integral_regular (h.regular m) hT,
    fun _ ht => h.integrated_repr m ht⟩⟩
  rw [← h.integrated_value ht]
  exact Hs.realRepresentative_continuous (by norm_num) _

include h in
theorem primitive_deriv (ht : t ∈ I) (x : Domain) :
    HasDerivWithinAt (fun r => primitive u r x) (u t x) I t := by
  letI := FiniteDimensional.complete ℝ V
  exact integral_derivative (h.evaluate x).continuousOn ht

end Curve
end Curvature.Einstein.Iteration
