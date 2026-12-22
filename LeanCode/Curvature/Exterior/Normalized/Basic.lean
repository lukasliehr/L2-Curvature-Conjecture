import Curvature.Exterior.RoundJets.Slice
import Curvature.Exterior.ScaledPhase
import Curvature.Exterior.SymbolJets.Inputs

/-!
# Momentum and direction in a fixed angular chart

For `st:fd094-2:phase-value` and `st:fd094-2:normalized-jets`, pass
from a momentum defect to separate bounds for the two momenta. The
time is held fixed and may be either cap. All jet norms below are
joint in the Cartesian and angular variables.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Normalized

open Angular (Space ChartPlane)
open RoundJets (W U Index omega position inside)
open Optical.JetProducts (jet)

variable {Λ R R₀ S s L ε : ℝ} {d : ScaledPhase Λ R R₀ S} {c : Index} {w : W}

def Ω (c : Index) (w : W) := (omega c w.snd).val

def P (d : ScaledPhase Λ R R₀ S) (c : Index) (s : ℝ) (w : W) :=
  d.p s w.fst (omega c w.snd)

theorem unit (c : Index) (w : W) : ‖Ω c w‖ = 1 :=
  norm_eq_of_mem_sphere (omega c w.snd)

theorem chart_eq (c : Index) (hw : w.snd ∈ U) :
    Ω c =ᶠ[𝓝 w] fun v : W => position c v.snd := by
  have hc : ContinuousAt (fun v : W => v.snd) w :=
    (WithLp.sndL 2 ℝ Space ChartPlane).continuous.continuousAt
  filter_upwards [hc (isOpen_ball.mem_nhds (inside hw))] with v hv
  exact RoundJets.omega_val c hv

theorem smooth_Ω (c : Index) (hw : w.snd ∈ U) : ContDiffAt ℝ ∞ (Ω c) w := by
  have hc := (Initial.Local.Rotation.inverse_smooth c).contDiffAt (isOpen_ball.mem_nhds (inside hw))
  exact (hc.comp w (WithLp.sndL 2 ℝ Space ChartPlane).contDiff.contDiffAt).congr_of_eventuallyEq
    (chart_eq c hw)

theorem Ω_jet (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ c : Index, ∀ w : W, w.snd ∈ U → jet m (Ω c) w ≤ C := by
  obtain ⟨C,hC,h⟩ := RoundJets.position_jets m
  refine ⟨C,hC,fun c w hw => ?_⟩
  rw [Optical.JetProducts.congr (chart_eq c hw)]
  exact h c w hw

theorem smooth_P (c : Index) (hs : s ∈ d.J) (hw : w.snd ∈ U) :
    ContDiffAt ℝ ∞ (P d c s) w := by
  have h := d.p_germ hs w.fst (RoundJets.chart_smooth c) (RoundJets.omega_mem c (inside hw))
  have he : RoundJets.chart c (omega c w.snd) = w.snd :=
    (RoundJets.chart c).right_inv (inside hw)
  rw [he] at h
  exact (ScaledPhase.germ_spatial hs h).comp (f := WithLp.prodContinuousLinearEquiv 2 ℝ Space ChartPlane) w
    (WithLp.prodContinuousLinearEquiv 2 ℝ Space ChartPlane).contDiff.contDiffAt

theorem shell (hq : ‖d.q s w.fst (omega c w.snd)‖ ≤ 1/4) :
    P d c s w ∈ ScaledPhase.M := by
  have h := (abs_norm_sub_norm_le (P d c s w) (Ω c w)).trans hq
  rw [unit,abs_le] at h
  constructor <;> linarith

theorem size (d : ScaledPhase Λ R R₀ S) (hl : 1 ≤ L) (he : ε ∈ Icc (0:ℝ) 1) :
    L * ε / R ≤ L * ε ∧ L * ε ≤ L := by
  have hp := zero_le_one.trans hl
  exact ⟨div_le_self (mul_nonneg hp he.1) d.scale, mul_le_of_le_one_right hp he.2⟩

/-- The constant is independent of the chart, ellipticity and scale. -/
theorem momentum (m : ℕ) {L : ℝ} (hl : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Λ R R₀ S s ε : ℝ} {d : ScaledPhase Λ R R₀ S}
      {c : Index} {w : W}, s ∈ d.J → w.snd ∈ U → ε ∈ Icc (0:ℝ) 1 →
      ‖d.q s w.fst (omega c w.snd)‖ ≤ 1/4 →
      jet m (fun v : W => d.q s v.fst (omega c v.snd)) w ≤ L*ε/R →
      ContDiffAt ℝ ∞ (fun v : W => d.p s v.fst (omega c v.snd)) w ∧
      d.p s w.fst (omega c w.snd) ∈ ScaledPhase.M ∧
      jet m (fun v : W => d.p s v.fst (omega c v.snd)) w ≤ C := by
  obtain ⟨A,hA,h⟩ := Ω_jet m
  refine ⟨L + A, add_pos (zero_lt_one.trans_le hl) (zero_lt_one.trans_le hA), ?_⟩
  intro Λ R R₀ S s ε d c w hs hw he hq hj
  have hp := smooth_P c hs hw
  have hΩ := smooth_Ω c hw
  have ha := Optical.JetProducts.add (u := P d c s - Ω c) (hp.sub hΩ) hΩ m
  rw [sub_add_cancel] at ha
  have hr := size d hl he
  exact ⟨hp,shell hq,ha.trans (add_le_add (hj.trans (hr.1.trans hr.2)) (h c w hw))⟩

end Curvature.Exterior.Normalized
