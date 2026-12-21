import Curvature.Initial.ForcedStrip.VectorTrace.Bulk.Basic
import Curvature.Initial.ForcedStrip.VectorTrace.Incoming
import Curvature.Initial.ForcedStrip.VectorTrace.Time

/-!
# Bounds supplied by the normal velocity and the incoming trace

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). Preserve the
factor ε on the coordinate remainder and the constant vector. Finiteness
of the quantity to be absorbed comes from the strong curves.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Norms (horizontal mixedComponents leafH stripLp)
open Phase (coordinate)
open Fields (timeCostSum)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {V : Ambient → Ambient} {T : Ambient → AmbientTensor 0 2}
    {B : Ambient → AmbientTensor 1 1} {c : Ambient}

namespace Fields

variable (h : Fields F g w V T B c ε)

theorem horizontal_le (F : Phase) (w : Sphere) (V : Ambient → Ambient) (c : Ambient) :
    horizontal F w 2 2 (coordinate (V - fun _ => c)) ≤ M F w V c := le_self_add

include h in
theorem finite_D : D F g w V T B c ε < ⊤ := by
  unfold D
  exact ENNReal.add_lt_top.mpr ⟨h.finite,ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.finite_M⟩

theorem normal_le (F : Phase) (g : Field) (w : Sphere) (V : Ambient → Ambient)
    (T : Ambient → AmbientTensor 0 2) (B : Ambient → AmbientTensor 1 1) (c : Ambient) (ε : ℝ) :
    mixedComponents F w 2 (1/2) (coordinate (F.vectorN g w V)) ≤ K F g w V T B c ε :=
  le_add_self.trans le_self_add

theorem data_le (F : Phase) (g : Field) (w : Sphere) (V : Ambient → Ambient)
    (T : Ambient → AmbientTensor 0 2) (B : Ambient → AmbientTensor 1 1) (c : Ambient) (ε : ℝ) :
    stripLp F g w 2 (Low.vectorSize g (F.dP g w (trace g T))) +
      stripLp F g w 2 (F.tensorPLength g w (normalForm F g w T)) ≤ D F g w V T B c ε :=
  le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))

include h

theorem velocity_bound (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) :
    timeCostSum F w V c ≤ 3 * (ENNReal.ofReal (timeCost CL) * D F g w V T B c ε) := by
  have hn := (normal_le F g w V T B c ε).trans_lt h.finite
  have hd : mixedComponents F w 2 (1/2) (coordinate (F.vectorN g w V)) +
      ENNReal.ofReal ε * (‖c‖ₑ + M F w V c) ≤ D F g w V T B c ε := by
    rw [mul_add,← add_assoc,D,K,mul_add]
    exact add_le_add (add_le_add le_add_self ((mul_le_mul_right le_self_add _).trans le_self_add)) le_rfl
  refine le_trans (b := ∑ _ : Fin 3, ENNReal.ofReal (timeCost CL) * D F g w V T B c ε) ?_
    (by simp)
  exact Finset.sum_le_sum fun i _ =>
    (time_bound H hsmall h.regular c h.finite_M hn i).trans (mul_le_mul_right hd _)

theorem horizontal_top :
    horizontal F w ⊤ (5/4) (coordinate (V - fun _ => c)) ≤
      ∑ i, Norms.timeSup (fun s => leafH F w s (5/4) (coordinate (V - fun _ => c) i)) :=
  Finset.sum_le_sum fun i _ =>
    Norms.mixedH_top_le (regular_component (regular_remainder h.regular c) i) _

theorem strip_value (H : Datum τ CL ε g k F) :
    Norms.stripSup F w (fun x => ‖V x - c‖) ≤ 3 * (ENNReal.ofReal (cost CL) * M F w V c) := by
  refine iSup₂_le fun x hx => ?_
  have hv : ‖V x - c‖ ≤ ∑ i, ‖V x i - c i‖ := by
    have hy := norm_sum_le (Finset.univ : Finset (Fin 3))
      (fun i => (V x - c) i • Sobolev.axis i)
    rw [Sobolev.sum_coord_axis] at hy
    simpa only [norm_smul,Sobolev.norm_axis,mul_one,PiLp.sub_apply] using hy
  refine le_trans (b := ∑ _ : Fin 3, ENNReal.ofReal (cost CL) * M F w V c) ?_ (by simp)
  simp only [← ofReal_norm,Real.norm_of_nonneg (norm_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal hv).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  exact Finset.sum_le_sum fun i _ => by rw [ofReal_norm]; exact remainder_bound H h.regular c i hx

end Fields
end Curvature.Initial.ForcedStrip.VectorTrace
