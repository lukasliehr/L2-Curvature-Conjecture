import Curvature.Harmonic.Transition.Estimates
import Curvature.Harmonic.Transition.Base.Ordered
import Curvature.Sobolev.Ball

/-!
# L³ convergence of lower derivatives in the transition estimates

For `st:fd019-2:atlas`, Step 3, prepend one index to the chosen word
to recover the full first derivative array. The L⁶ inequality on the
given ball applies before any extension of the cutoff product.
-/

open Filter MeasureTheory Metric
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Harmonic.Transition

open Sobolev Extension.Ball.Density
open Sobolev.Ball (region Q)
open FixedChart (Strong measure)

variable {c : X} {R : ℝ} {k : ℕ} {w : ℕ → Scalar}

theorem Small.three (h : Small (ball c R) (k+1) w) (hR : 0 < R)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (ball c R)) (l : List (Fin 3)) (hl : l.length ≤ k) :
    Strong (measure c R) 3 (fun n => directional (l.map axis) (w n)) 0 := by
  let v (n : ℕ) := directional (l.map axis) (w n)
  have hv : Strong (measure c R) 2 v 0 := h l (by omega)
  have hg (i : Fin 3) : Strong (measure c R) 2 (fun n x => D₁ (v n) x i) 0 :=
    h (i :: l) (by simpa using hl)
  have hG : Strong (measure c R) 2 (fun n => D₁ (v n)) 0 := by
    refine ⟨fun n => memLp_piLp_iff.mpr fun i => (hg i).mem n, MemLp.zero,?_⟩
    simp only [sub_zero]
    exact tendsto_gradient_of_entries (by norm_num) (fun n i => ((hg i).mem n).1)
      (fun i => by simpa only [sub_zero] using (hg i).tendsto)
  have hd (n) : HasWeakGradient (region c R) (v n) (D₁ (v n)) := by
    have hc : ContDiffOn ℝ 1 (v n) (region c R) := by
      simpa using! directional_contDiffOn (vs := l.map axis) (k := 1) (j := 1 + l.length)
        isOpen_ball ((hw n).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)) (by simp)
    exact ⟨hc.continuousOn.locallyIntegrableOn measurableSet_ball,
      fun i => hasWeakDeriv_of_contDiffOn hc (axis i)⟩
  have hq : Tendsto (fun n => Q (region c R) 1 (v n) (D₁ (v n)) 0) atTop (𝓝 0) := by
    simpa [Q] using (((Base.size_zero hv).pow 2).add ((Base.size_zero hG).pow 2)).sqrt
  have hs (n) := (Sobolev.Ball.first_order hR (hv.mem n) (hG.mem n) (hd n)).1
  have h₆ : Strong (measure c R) 6 v 0 := by
    refine ⟨fun n => (hs n).1,MemLp.zero,?_⟩
    simp only [sub_zero]
    have ht := ENNReal.tendsto_ofReal (hq.const_mul (S₃ * Sobolev.Ball.B R))
    rw [mul_zero, ENNReal.ofReal_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le) fun n => (hs n).2
  letI : IsFiniteMeasure (measure c R) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact h₆.mono_exponent (by norm_num) (by norm_num)

end Curvature.Harmonic.Transition
