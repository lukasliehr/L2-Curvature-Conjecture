import Curvature.Extension.Classical.Low.Estimate
import Curvature.Extension.Classical.Low.Projection
import Curvature.Extension.Classical.Residual.Trace

/-!
# Agreement and the global constraints

Lemma 42.7 (`st:classical-extension:low-properties`). The branch and all
thresholds are fixed before the input datum. The conclusion includes
agreement on classes, both equations and sign reversal for the same branch.
-/

open Filter MeasureTheory Metric Set Curvature.Extension.Selection
open Curvature.Hilbert.ImplicitBall (pair)
open scoped ContDiff ENNReal

noncomputable section

namespace Curvature.Extension.Classical.Low

open Residual
open scoped Curvature.Extension.Radial.RightInverse
attribute [local instance] inputSpace correctionReal pairReal sourceReal paramSpace
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 400000

def BoundsOnPair (c : Choices) (d : Data) (z : Correction) (C Csup : ℝ) : Prop :=
  ‖z‖ + ‖J (pair z (d.seedClass c))‖ ≤ C * d.δ.toReal ∧
  ((fun x => d.joinedMetric c z x - eSym) = (Residual.h (pair z (d.seedClass c))).representative ∧
    matrixField (Residual.k (pair z (d.seedClass c))).repr =ᵐ[volume] d.joinedSecond c z) ∧
  Elliptic (d.joinedMetric c z) ∧
  ∀ x, p x ^ (1 / 2 : ℝ) * ‖d.joinedMetric c z x - eSym‖ ≤ Csup * C * d.δ.toReal

def GlobalConstraints (c : Choices) (d : Data) (z : Correction) : Prop :=
  Radial.ExteriorCorrection z ∧
  (d.joinedMetric c z =ᵐ[volume.restrict Radial.innerBall] d.g ∧
    d.joinedSecond c z =ᵐ[volume.restrict Radial.innerBall] matrixField d.k) ∧
  (∀ x, metricTrace (matrixField (d.joinedMetric c z)) (d.joinedSecond c z) x = 0) ∧
  PhiRaw z (d.seedClass c) =ᵐ[volume] 0 ∧ Phi (pair z (d.seedClass c)) = 0 ∧
  z = Radial.Q c.transition 0 (F (pair z (d.seedClass c)))

def Properties (c : Choices) (d : Data) (s : Param → Correction) (ε₀ C Csup : ℝ) : Prop :=
  let z := selected s (d.seedClass c)
  let z' := selected s (d.reversed.seedClass c)
  d.seedClass c ∈ closedBall 0 ε₀ ∧ BoundsOnPair c d z C Csup ∧ GlobalConstraints c d z ∧
    d.reversed.δ = d.δ ∧ d.reversed.joinedMetric c z' = d.joinedMetric c z ∧
    d.reversed.joinedSecond c z' =ᵐ[volume] -d.joinedSecond c z

variable {c : Choices} {K : ℝ} {M : ℕ → ℝ} {s : Param → Correction}

theorem field_eq {d : Data} {z : Correction} (hy : pair z (d.seedClass c) ∈ ball (0 : Input) τ) :
    (fun x => d.joinedMetric c z x - eSym) = (Residual.h (pair z (d.seedClass c))).representative ∧
    matrixField (Residual.k (pair z (d.seedClass c))).repr =ᵐ[volume] d.joinedSecond c z := by
  refine ⟨?_, k_matrix hy⟩
  funext x
  have he : d.joinedMetric c z x = eSym + (h (pair z (d.seedClass c))).representative x :=
    metricField_eq (pair z (d.seedClass c)) x
  rw [he, add_sub_cancel_left]

theorem joined_elliptic {d : Data} {z : Correction}
    (hy : pair z (d.seedClass c) ∈ ball (0 : Input) τ) : Elliptic (d.joinedMetric c z) := by
  let y : Input := pair z (d.seedClass c)
  have he : d.joinedMetric c z = metricField y.fst y.snd := rfl
  rw [he]
  exact elliptic (y := y) hy

theorem joined_trace {d : Data} {z : Correction}
    (hy : pair z (d.seedClass c) ∈ ball (0 : Input) τ) :
    ∀ x, metricTrace (matrixField (d.joinedMetric c z)) (d.joinedSecond c z) x = 0 := by
  let y : Input := pair z (d.seedClass c)
  have hg : matrixField (d.joinedMetric c z) = metric y.fst y.snd := rfl
  have hk : d.joinedSecond c z = joinedK y.fst y.snd := rfl
  rw [hg, hk]
  exact metricTrace_joinedK (y := y) hy

theorem selected_pair_bounds (h : Estimates c K M) (b : Branch c K M s) {d : Data} {CP : ℝ}
    (hp : d.seedClass c ∈ closedBall 0 (threshold τ K M))
    (hc : ‖d.seedClass c‖ ≤ CP * d.δ.toReal) :
    BoundsOnPair c d (selected s (d.seedClass c)) (lowConstant K CP M) supConstant := by
  have hy := ball_mem h b hp
  have hl := low_bound h b hp hc
  refine ⟨hl, field_eq (d := d) (c := c) hy, ?_, ?_⟩
  · exact joined_elliptic hy
  · exact metric_decay (c := c) (d := d) (z := selected s (d.seedClass c)) hl

theorem selected_constraints (h : Estimates c K M) (b : Branch c K M s) {d : Data}
    (hp : d.seedClass c ∈ closedBall 0 (threshold τ K M)) :
    GlobalConstraints c d (selected s (d.seedClass c)) := by
  have he := (exterior_selection h b hp).1
  exact ⟨he, d.agreement c he, joined_trace (ball_mem h b hp),
    vanishing_raw h b hp, vanishing_constraints h b hp, (on_closed_ball h b hp).2.1⟩

theorem properties (h : Estimates c K M) (b : Branch c K M s) {d : Data} {CP : ℝ}
    (hp : d.seedClass c ∈ closedBall 0 (threshold τ K M))
    (hc : ‖d.seedClass c‖ ≤ CP * d.δ.toReal) :
    Properties c d s (threshold τ K M) (lowConstant K CP M) supConstant := by
  exact ⟨hp, selected_pair_bounds h b hp hc, selected_constraints h b hp,
    d.δ_reversed, joined_reversed h b hp⟩

/-- The bounds work for every choice satisfying the preceding estimates. -/
theorem low_properties (h : Estimates c K M) (b : Branch c K M s) {ε CP : ℝ}
    {C : ℕ → ℝ → ℝ} (he : 0 < ε) (hp : 0 < CP)
    (hfree : ∀ d : Data, Weighted.unweightedNorm (B 1) 2 d.perturbation ≤ ENNReal.ofReal ε →
      FreeBounds c d CP C) :
    let ε₀ := threshold τ K M
    0 < smallness ε CP ε₀ ∧ 1 ≤ lowConstant K CP M ∧ 1 ≤ supConstant ∧
    ∀ d : Data, d.δ ≤ ENNReal.ofReal (smallness ε CP ε₀) →
      Properties c d s ε₀ (lowConstant K CP M) supConstant := by
  refine ⟨smallness_pos he hp h.sizes.threshold_pos, le_max_left _ _, supConstant_ge_one, ?_⟩
  intro d hd
  obtain ⟨_,hs,hm⟩ := seed_small he hp h.sizes.threshold_pos hfree hd
  exact properties h b hm hs

/-- All auxiliary bounds and the map can be chosen from the fixed choices alone. -/
theorem uniform_low (c : Choices) :
    ∃ (K : ℝ) (M : ℕ → ℝ) (s : Param → Correction) (ε CP : ℝ),
      Estimates c K M ∧ Branch c K M s ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < CP ∧
      0 < smallness ε CP (threshold τ K M) ∧ 1 ≤ lowConstant K CP M ∧ 1 ≤ supConstant ∧
      ∀ d : Data, d.δ ≤ ENNReal.ofReal (smallness ε CP (threshold τ K M)) →
        Properties c d s (threshold τ K M) (lowConstant K CP M) supConstant := by
  obtain ⟨K,M,h⟩ := estimates_exist c
  obtain ⟨s,b⟩ := branch_exists h
  obtain ⟨ε,CP,C,he,he',hp,_,hf⟩ := free c
  exact ⟨K,M,s,ε,CP,h,b,he,he',hp,low_properties h b he hp hf⟩

end Curvature.Extension.Classical.Low
