import Curvature.Harmonic.Transition.Gain.Cutoff
import Curvature.Harmonic.Transition.Differentiated

/-!
# The two interior gains for a transition component

In `st:fd019-2:atlas`, Step 3, use a smaller ball for each gain.
After absorption the localized derivatives converge in H² and
uniformly. The cutoff is constant on the inner open ball, so no
cutoff derivatives remain in the conclusions.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Transition
open FixedChart (MetricField)
open RicciCoordinates (part)
open RadialCutoff (η)

variable {c : X} {r R : ℝ} {U : Set X} {A : ℕ → MetricField} {B : MetricField} {w : ℕ → Scalar}

theorem gain_one (hr : 0 < r) (hrR : r < R) (hc : Metric.closedBall c R ⊆ U)
    (hA : InverseConvergence U A B) (ha : ∀ n, ∀ x ∈ U, ‖A n x - 1‖ ≤ 1/2)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) U) (hl : Small (ball c R) 2 w)
    (hf : Small (ball c R) 2 (fun n => principal (A n) (w n))) :
    Small (ball c r) 3 w ∧ ∀ i, TendstoUniformlyOn (fun n => part i (w n)) 0 atTop (ball c r) := by
  obtain ⟨hφ,hk,hs,_,h₁,_⟩ := radial_cutoff (Or.inr rfl) c hr hrR
  have hsub := ball_subset_ball (x := c) hrR.le
  have hv := ball_subset_closedBall.trans hc
  obtain ⟨h₂,ht⟩ := cutoff_gain (v := fun i n => part i (w n)) isOpen_ball isOpen_ball
    hsub (fun n => (hA.smooth n).mono hv) (fun n x hx => ha n x (hv hx))
    hφ hk hs h₁ (fun i n => smooth_part isOpen_ball ((hw n).mono hv) i)
    (fun i => hl.derivative i)
    (differentiated_one (hr.trans hrR) hc hw hA hl hf hφ)
  exact ⟨Small.of_part ((hl.mono hsub) [] (by simp)) h₂,ht⟩

theorem gain_two (hr : 0 < r) (hrR : r < R) (hc : Metric.closedBall c R ⊆ U)
    (hA : InverseConvergence U A B) (ha : ∀ n, ∀ x ∈ U, ‖A n x - 1‖ ≤ 1/2)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) U) (hl : Small (ball c R) 3 w)
    (hf : Small (ball c R) 2 (fun n => principal (A n) (w n))) :
    Small (ball c r) 4 w ∧ ∀ i j,
      TendstoUniformlyOn (fun n => part i (part j (w n))) 0 atTop (ball c r) := by
  obtain ⟨hφ,hk,hs,_,h₁,_⟩ := radial_cutoff (Or.inr rfl) c hr hrR
  have hsub := ball_subset_ball (x := c) hrR.le
  have hv := ball_subset_closedBall.trans hc
  obtain ⟨h₂,ht⟩ := cutoff_gain
    (v := fun i : Fin 3 × Fin 3 => fun n => part i.1 (part i.2 (w n)))
    isOpen_ball isOpen_ball hsub (fun n => (hA.smooth n).mono hv)
    (fun n x hx => ha n x (hv hx)) hφ hk hs h₁
    (fun i n => smooth_part isOpen_ball (smooth_part isOpen_ball ((hw n).mono hv) i.2) i.1)
    (fun i => (hl.derivative i.2).derivative i.1)
    (differentiated_two (hr.trans hrR) hc hw hA hl hf hφ)
  refine ⟨Small.of_part ((hl.mono hsub) [] (by simp)) (fun j => ?_),fun i j => ht (i,j)⟩
  exact Small.of_part ((hl.mono hsub) [j] (by simp)) (fun i => h₂ (i,j))

end Curvature.Harmonic.Transition
