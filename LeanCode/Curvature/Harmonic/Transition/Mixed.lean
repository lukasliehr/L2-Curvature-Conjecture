import Curvature.Harmonic.Transition.Estimates
import Curvature.Harmonic.ComposeCutoff.Slots

/-!
# Reassembling the ordered transition estimates

For `st:fd019-2:atlas`, use the three separate uniform bounds and
the L² bounds on ordered words. Smoothness identifies the latter with
the derivatives used for the two norms.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff
noncomputable section

namespace Curvature.Harmonic.Transition

open RicciCoordinates (part)
open Sobolev (directional axis)
open Weighted (StringIndex)
open LimitNotation (classicalArray)

variable {U : Set X} {f w : ℕ → Scalar} {u : Scalar}

private theorem uniform_word (h : TendstoUniformlyOn w 0 atTop U)
    (h₁ : ∀ i, TendstoUniformlyOn (fun n => part i (w n)) 0 atTop U)
    (h₂ : ∀ i j, TendstoUniformlyOn (fun n => part i (part j (w n))) 0 atTop U)
    (l : List (Fin 3)) (hl : l.length ≤ 2) :
    TendstoUniformlyOn (fun n => directional (l.map axis) (w n)) 0 atTop U := by
  match l with
  | [] => exact h
  | [i] => exact h₁ i
  | [i,j] => exact h₂ i j
  | _ :: _ :: _ :: _ => simp at hl

theorem mixed_of_small (ho : IsOpen U) (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U)
    (hu : ContDiffOn ℝ ∞ u U)
    (h : TendstoUniformlyOn (fun n => f n - u) 0 atTop U)
    (h₁ : ∀ i, TendstoUniformlyOn (fun n => part i (f n - u)) 0 atTop U)
    (h₂ : ∀ i j, TendstoUniformlyOn (fun n => part i (part j (f n - u))) 0 atTop U)
    (h₃ : Small U 4 (fun n => f n - u)) : Mixed U f u := by
  have he {m} (σ : StringIndex m) (n) (x) (hx : x ∈ U) :
      directional ((List.ofFn σ).map axis) (f n - u) x =
      Mixed.slot σ (f n) x - Mixed.slot σ u x :=
    Mixed.classical_sub ho (hf n) hu σ hx
  refine Mixed.of_slots ho (.of_forall hf) hu ?_ ?_
  · intro j hj σ
    have hl := uniform_word h h₁ h₂ (List.ofFn σ) (by simpa using hj)
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl ε hε] with n hn x hx
    have ha := hn x hx
    rwa [Pi.zero_apply, dist_zero_left, he σ n x hx, ← dist_eq_norm, dist_comm] at ha
  · intro j hj σ
    have hl := (h₃ (List.ofFn σ) (by simpa using (hj.trans (by decide : 3 ≤ 4)))).tendsto
    refine hl.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    rw [sub_zero]
    exact he σ n x hx

end Curvature.Harmonic.Transition
