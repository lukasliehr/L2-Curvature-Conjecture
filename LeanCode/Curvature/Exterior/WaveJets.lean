import Curvature.Exterior.WaveFormula
import Curvature.Exterior.WaveJets.Scaling
import Curvature.Exterior.WaveJets.Estimate

/-!
# Scaled estimates for the wave coefficient

Lemma 70.34 (`st:fd094-2:wave-jets`). All spatial derivatives
and both differentiated coefficients are evaluated on a fixed slice,
including at the physical caps. The highest derivative used on the
metric and normal is one order above the requested wave jet.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.WaveJets

open Angular (Space ChartPlane)
open RoundJets (W Index omega U)
open Normalized (G N Ω b)
open Optical.JetProducts (jet nonneg derivative)
open WaveFormula (Maximal)

set_option synthInstance.maxSize 3072

variable {Λ R R₀ S s L ε : ℝ} {d : ScaledPhase Λ R R₀ S} {c : Index} {w : W} {m : ℕ}

/-- An equality of germs in both sets of variables. -/
theorem wave_eq (hm : Maximal d) (hs : s ∈ d.J) (c : Index) (hw : w.snd ∈ U) :
    wave d c s =ᶠ[𝓝 w] expression R (fun v => (b d c s v)⁻¹) (N d c s)
      (G d s) (dh d s) (fderiv ℝ (N d c s + Ω c)) (fun v => kR d s v.fst) := by
  have hc : ContinuousAt (fun v : W => v.snd) w :=
    (WithLp.sndL 2 ℝ Space ChartPlane).continuous.continuousAt
  filter_upwards [hc (isOpen_ball.mem_nhds hw)] with v hv
  rw [wave, WaveFormula.wave_formula d hm (d.scaled_time hs), expression,
    divergence hs c hv, b_eq hs c, normal_eq hs c, Parabolic.Graph.form_inner,
    real_inner_comm]
  rfl

theorem pointwise (hm : Maximal d) (hs : s ∈ d.J) (hw : w.snd ∈ U)
    (hl : 1 ≤ L) (he : ε ∈ Icc (0:ℝ) 1)
    (hh : jet (m+1) (fun y => d.h s y - 1) w.fst ≤ L*ε)
    (hk : jet m (kR d s) w.fst ≤ L*ε/R)
    (hn : jet (m+1) (N d c s + Ω c) w ≤ L*ε)
    (hb : jet m (N d c s) w + jet m (fun v => (b d c s v)⁻¹) w ≤ L) :
    jet m (wave d c s) w ≤ bound m (InverseJets.C 3 Λ (L^2) m) L * ε / R := by
  let X := WithLp.fstL 2 ℝ Space ChartPlane
  have hx (v : W) : ‖X v‖ ≤ ‖v‖ := WithLp.norm_fst_le _ v
  obtain ⟨sn,sr⟩ := regular hs c hw
  have sD : ContDiffAt ℝ ∞ (fderiv ℝ (N d c s + Ω c)) w :=
    (sn.add (Normalized.smooth_Ω c hw)).fderiv_right (by simp)
  have sh : ContDiff ℝ ∞ (fun y => d.h s y - 1) := (d.smooth_h.spatial hs).sub contDiff_const
  have sH := sh.fderiv_right (m := ∞) (by simp)
  have sk := k_smooth hs
  have jh := (SymbolJets.pre X hx sH m w).trans (derivative.trans hh)
  have jk := (SymbolJets.pre X hx sk m w).trans hk
  have jg := (Normalized.metric_jets hs hl he
    ((Optical.JetProducts.mono (Nat.le_succ m)).trans hh)).1
  rw [Optical.JetProducts.congr (wave_eq hm hs c hw)]
  exact expression_le d.scale_pos sr sn (Normalized.smooth_G hs).contDiffAt
    (sk.comp X.contDiff).contDiffAt (sH.comp X.contDiff).contDiffAt sD
    ((le_add_of_nonneg_left nonneg).trans hb) ((le_add_of_nonneg_right nonneg).trans hb)
    jg jk jh (derivative.trans hn)

/-- The same positive constant works on the full product of the time
interval, the spatial annulus and the given chart. -/
theorem estimate (m : ℕ) (Λ : ℝ) (hl : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R R₀ S ε : ℝ} (d : ScaledPhase Λ R R₀ S) (c : Index),
      Maximal d → ε ∈ Icc (0:ℝ) 1 →
      (∀ s ∈ d.J, ∀ Y ∈ ScaledPhase.B,
        jet (m+1) (fun y => d.h s y - 1) Y ≤ L*ε ∧ jet m (kR d s) Y ≤ L*ε/R) →
      (∀ s ∈ d.J, ∀ w : W, w.fst ∈ ScaledPhase.B → w.snd ∈ U →
        jet (m+1) (N d c s + Ω c) w ≤ L*ε ∧
        jet m (N d c s) w + jet m (fun v => (b d c s v)⁻¹) w ≤ L) →
      ∀ s ∈ d.J, ∀ w : W, w.fst ∈ ScaledPhase.B → w.snd ∈ U →
        jet m (wave d c s) w ≤ C*ε/R := by
  let A := bound m (InverseJets.C 3 Λ (L^2) m) L
  refine ⟨max 1 A, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro R R₀ S ε d c hm he ha hb s hs w hy hw
  obtain ⟨hh,hk⟩ := ha s hs w.fst hy
  obtain ⟨hn,hr⟩ := hb s hs w hy hw
  exact (pointwise hm hs hw hl he hh hk hn hr).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) he.1) d.scale_pos.le)

end Curvature.Exterior.WaveJets
