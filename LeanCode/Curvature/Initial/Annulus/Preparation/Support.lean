import Curvature.Initial.Annulus.Auxiliary.Result
import Curvature.Initial.ForcedStrip.Data
import Curvature.Initial.CubeVolume

/-!
# The angular defect bounds

Lemma 45.2 (`st:initial-cont:normalized-preparation`). Close the
supports in the annulus and bound its measure with the open cube.
The four suprema in the angular hypothesis may have different
maximizing points.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Preparation

open Parabolic.Graph (Field Ambient)
open ForcedStrip (geometricC1)

theorem closed_shell : IsClosed shell :=
  isClosed_Icc.preimage continuous_norm

theorem shell_subset : shell ⊆ closedBall (0 : Ambient) 1 :=
  fun _ hx => mem_closedBall_zero_iff.mpr hx.2

theorem compact_shell : IsCompact shell :=
  (isCompact_closedBall _ _).of_isClosed_subset closed_shell shell_subset

theorem volume_shell : volume shell ≤ ENNReal.ofReal 64 := by
  have he : shell ⊆ openCube 0 2 := by
    intro x hx i
    have hu := (PiLp.norm_apply_le x i).trans hx.2
    rw [Real.norm_eq_abs] at hu
    change (0:ℝ) - 2 < x i ∧ x i < 0 + 2
    constructor <;> linarith [(abs_le.mp hu).1,(abs_le.mp hu).2]
  exact (measure_mono he).trans_eq ((cube_volume _ (by norm_num : (0:ℝ) < 2)).trans (by norm_num))

variable {CD CH ε : ℝ} {L : ℕ → ℝ} {h l g k : Field}
    (H : Auxiliary.Result CD CH ε L h l g k)
include H

theorem support : tsupport (E g k) ∪ tsupport (J g k) ⊆ shell :=
  union_subset (closure_minimal (subset_union_left.trans H.support) closed_shell)
    (closure_minimal (subset_union_right.trans H.support) closed_shell)

theorem geometric (hc : 1 ≤ CD) (he : 0 ≤ ε) :
    geometricC1 g k ≤ ENNReal.ofReal (4 * CD * ε) := by
  have hb (x : Ambient) :
      |E g k x| ≤ CD * ε ∧ dELength g k x ≤ CD * ε ∧
        jLength g k x ≤ CD * ε ∧ covJLength g k x ≤ CD * ε := by
    have h₀ := H.pointwise x
    unfold defectLength at h₀
    have h₁ : 0 ≤ dELength g k x := Real.sqrt_nonneg _
    have h₂ : 0 ≤ jLength g k x := Real.sqrt_nonneg _
    have h₃ : 0 ≤ covJLength g k x := Real.sqrt_nonneg _
    refine ⟨?_,?_,?_,?_⟩ <;> linarith [abs_nonneg (E g k x)]
  have hp : 0 ≤ CD * ε := mul_nonneg (zero_le_one.trans hc) he
  rw [show 4*CD*ε = CD*ε + CD*ε + CD*ε + CD*ε by ring,
    ENNReal.ofReal_add (by positivity) hp,ENNReal.ofReal_add (by positivity) hp,
    ENNReal.ofReal_add hp hp]
  exact add_le_add (add_le_add (add_le_add
    (iSup_le fun x => ENNReal.ofReal_le_ofReal (hb x).1)
    (iSup_le fun x => ENNReal.ofReal_le_ofReal (hb x).2.1))
    (iSup_le fun x => ENNReal.ofReal_le_ofReal (hb x).2.2.1))
    (iSup_le fun x => ENNReal.ofReal_le_ofReal (hb x).2.2.2)

end Curvature.Initial.Annulus.Preparation
