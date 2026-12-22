import Curvature.Exterior.GraphJets.Bounds.Apply
import Curvature.Exterior.GraphJets.Model.Composition

/-!
# Joint application to one comparison graph

For `st:fd094-1:graph-jets`, the two smooth maps are evaluated at
the same point of the compact range. The forcing retains the same
smallness factor even when the amplitude vanishes.
-/

open Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GraphJets.Bounds

open Einstein (Mat SpatialVector)
open Optical.JetProducts (jet jet_le term value)
open Extension.Ball.Density (D₂)
open Interior (O)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 350000

variable {m : ℕ} {R B W T : ℝ}

def Uniform (m : ℕ) (W : ℝ) : Prop :=
  ∀ P ∈ Coefficients.K, jet m Coefficients.A P ≤ W ∧ jet m Coefficients.J P ≤ W

theorem uniform (m : ℕ) : ∃ W, 0 < W ∧ Uniform m W := by
  obtain ⟨W,hw,h⟩ := Coefficients.jet_bounds m
  exact ⟨W,hw,fun P hp => ⟨jet_le fun i hi => (h i hi P hp).1,
    jet_le fun i hi => (h i hi P hp).2⟩⟩

variable {p : Parameters} {η τ M H t : ℝ} {f : Fields} {j : ℕ} {c z : SpatialVector}
    {C : ℕ → ℝ} {d : Comparison p η f j c τ M C} {Y : ℝ × SpatialVector → SpatialVector}
    (h : Buffered d H Y) (ht : t ∈ Icc 0 (width f j)) (hz : z ∈ O (3/8))

include h ht hz

theorem actual (hm : 1 ≤ m) (hR : 1 ≤ R) (hB : 1 ≤ B) (hW : 0 < W) (hT : 0 ≤ T)
    (hw : Uniform m W) (hl : jet (m-1) (state d Y t) z ≤ R)
    (hh : jet m (state d Y t) z ≤ R * (1+T))
    (hq : jet m (Q₁ d Y t) z ≤ B * f.amplitude j) :
    jet m (A d Y t) z ≤ cost m R B W * (1+T) ∧
      jet m (forcing d Y t) z ≤ cost m R B W * f.amplitude j * (1+T) := by
  have hp := state_mem d h ht hz
  have hn := Coefficients.U_open.mem_nhds (Coefficients.K_subset hp)
  have hs := (state_smooth d h ht).contDiffAt (isOpen_ball.mem_nhds hz)
  have hd := (Q₁_smooth d h ht).contDiffAt (isOpen_ball.mem_nhds hz)
  have he : A d Y t = Coefficients.A ∘ state d Y t := funext (A_state d Y t)
  have hj : forcing d Y t = fun w => Coefficients.J (state d Y t w) (Q₁ d Y t w) :=
    funext (forcing_state d Y t)
  have hpair := applied (E := SpatialVector) (F := Coefficients.State) (G := Coefficients.Jet)
    (P := state d Y t) (Q := Q₁ d Y t) (z := z)
    (H := Mat 3) (A := Coefficients.A) (J := Coefficients.J)
    hm hR hB hW hT (d.input.amplitude_nonneg j) hs hd
    (Coefficients.A_smooth.contDiffAt hn) (Coefficients.J_smooth.contDiffAt hn)
    (hw _ hp).1 (hw _ hp).2 hl hh hq
  rw [he,hj]
  exact hpair

theorem first_actual (hW : Uniform 1 W) (hB : 1 ≤ B)
    (hG : jet 1 (fun w => (d.G (d.graph Y t w)).val - Einstein.eta.val) z ≤
      B * f.amplitude j) :
    ‖(fderiv ℝ (A d Y t) z : Chart.Lin SpatialVector (Mat 3))‖ ≤
      W * B * (f.amplitude j + ‖D₂ (u d Y t) z‖) := by
  have hp := state_mem d h ht hz
  have hn := Coefficients.U_open.mem_nhds (Coefficients.K_subset hp)
  have hs := (state_smooth d h ht).contDiffAt (isOpen_ball.mem_nhds hz)
  have he : A d Y t = Coefficients.A ∘ state d Y t := funext (A_state d Y t)
  rw [he,mul_assoc]
  exact first_comp (Coefficients.A_smooth.contDiffAt hn) hs (hW _ hp).1
    (state_deriv h ht hz hB hG)

theorem zero_actual (hW : Uniform 0 W) (hW' : 0 < W)
    (hq : jet 0 (Q₁ d Y t) z ≤ B * f.amplitude j) :
    |forcing d Y t z| ≤ W * B * f.amplitude j := by
  have hp := state_mem d h ht hz
  have hj := (value (u := Coefficients.J) (x := state d Y t z)).trans (hW _ hp).2
  have hb := (value (u := Q₁ d Y t) (x := z)).trans hq
  have he := ContinuousLinearMap.le_opNorm (𝕜 := ℝ) (𝕜₂ := ℝ)
    (Coefficients.J (state d Y t z)) (Q₁ d Y t z)
  rw [forcing_state,← Real.norm_eq_abs,mul_assoc]
  exact he.trans (mul_le_mul hj hb (norm_nonneg _) hW'.le)

end Curvature.Exterior.GraphJets.Bounds
