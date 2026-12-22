import Curvature.Initial.PacketInput.Area
import Curvature.Initial.SelectedTheta
import Curvature.Initial.SelectedLog
import Curvature.Initial.VerticalTrace

/-!
# Selected cap estimates in the scalar packet

Step 3 of `st:initial-bounds:selected-phase:geometry`. The real mixed
Hessian size, angular Cartesian arrays and gradient lengths all refer
to the plus phase of the packet. Its leaf measure agrees with the
embedded graph measure at every level, including exceptional levels
of a time integral.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedCaps
open Angular (Sphere Space)
open PacketInput (Parameters Base)
open SelectedCartesian (dTheta firstLength)
open ShellPointwise (gradLength)
open DiagonalCaps (Geometry H1real)
open ForcedStrip.Low (symbolLength)
open Continuity (dV)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

def cost (C : ℝ) := 6 * C

variable {P : Parameters} {ε C : ℝ} (d : Base P ε)

theorem cost_one (hc : 1 ≤ C) : 1 ≤ cost C :=
  one_le_mul_of_one_le_of_one_le (by norm_num) hc

theorem trace_cost (hc : 1 ≤ C) : √(2 * √5) ≤ cost C := by
  have hh : √5 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  apply Real.sqrt_le_iff.mpr
  refine ⟨zero_le_one.trans (cost_one hc),?_⟩
  exact (show 2 * √5 ≤ (6:ℝ)^2 by linarith).trans
    (pow_le_pow_left₀ (by norm_num) (by unfold cost; linarith) 2)

theorem area_trace {E : Type*} [NormedAddCommGroup E] (w : Sphere) (f : Space → E) :
    d.geometry.traceSup w f = d.graph.M w 2 f := by
  unfold Geometry.traceSup
  simp_rw [d.same_area]
  rfl

theorem g6 (htr : √(2 * √5) ≤ P.C) : d.geometry.G6 P.C := by
  refine ⟨P.pos,?_,?_⟩
  · intro ι _ f hs hk
    simp_rw [area_trace]
    exact (d.graph.trace_sup_real hs hk).trans
      (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal htr) _) _)
  · intro ι _ f hs hk
    simp_rw [area_trace]
    exact (d.graph.trace_sup_complex hs hk).trans
      (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal htr) _) _)

local notation "r" => d.graph.toRegular
local notation "δ" => ENNReal.ofReal (C * ε)

theorem g5 (hle : C ≤ P.C)
    (hM : ∀ w, d.graph.M w 2 (gradLength r (d.graph.phase w).logA) ≤ δ) :
    d.geometry.G5 ε P.C := by
  intro w
  rw [area_trace]
  exact (hM w).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle d.size.1.le))

private theorem sum_bound {D : ℝ} (hc : 1 ≤ C) (he : 0 ≤ ε) (hD : cost C ≤ D) :
    δ + δ + δ + δ ≤ ENNReal.ofReal (D * ε) ∧
    δ + δ + δ + δ + δ + δ ≤ ENNReal.ofReal (D * ε) := by
  have hh := zero_le_one.trans hc
  have h₀ : δ + δ + δ + δ + δ + δ ≤ ENNReal.ofReal (D * ε) := by
    simp only [← ENNReal.ofReal_add (by positivity : 0 ≤ C*ε) (by positivity : 0 ≤ C*ε)]
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by unfold cost at hD; linarith only [mul_le_mul_of_nonneg_right hD he])
  exact ⟨le_self_add.trans (le_self_add.trans h₀),h₀⟩

theorem g3 (hc : 1 ≤ C) (hcost : cost C ≤ P.C)
    (hθ : ∀ w, SelectedTheta.Result r w C ε)
    (hlog : ∀ w, SelectedLog.Result r w C ε)
    (hT : ∀ w, H1real (dTheta r w) ≤ δ) :
    d.geometry.G3 ε P.C := by
  intro w
  rw [d.volume_eq,(SelectedTheta.geometry_lengths d w).2,(SelectedTheta.geometry_lengths d w).1]
  exact (add_le_add (add_le_add (add_le_add (hlog w).directional (hθ w).derivative)
    (hθ w).two) (hT w)).trans (sum_bound hc d.size.1.le hcost).1

theorem g4 (hc : 1 ≤ C) (hcost : cost C ≤ P.C)
    (hθ : ∀ w, SelectedTheta.Result r w C ε)
    (hlog : ∀ w, SelectedLog.Result r w C ε)
    (hN : ∀ w, eLpNorm (firstLength d.graph.cartesian (d.graph.N w)) 4 (dV d.g) ≤ δ)
    (hΓ : eLpNorm (symbolLength d.g) 4 (dV d.g) ≤ δ) :
    d.geometry.G4 ε P.C := by
  intro w
  rw [d.volume_eq,(SelectedTheta.geometry_lengths d w).1]
  exact (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (hlog w).gradient_two (hlog w).gradient_four)
      (hθ w).four) (hlog w).angular_two) (hN w)) hΓ).trans (sum_bound hc d.size.1.le hcost).2

theorem estimate (hc : 1 ≤ C) (hcost : cost C ≤ P.C)
    (hθ : ∀ w, SelectedTheta.Result r w C ε)
    (hlog : ∀ w, SelectedLog.Result r w C ε)
    (hT : ∀ w, H1real (dTheta r w) ≤ δ)
    (hN : ∀ w, eLpNorm (firstLength d.graph.cartesian (d.graph.N w)) 4 (dV d.g) ≤ δ)
    (hΓ : eLpNorm (symbolLength d.g) 4 (dV d.g) ≤ δ)
    (hM : ∀ w, d.graph.M w 2 (gradLength r (d.graph.phase w).logA) ≤ δ) :
    d.geometry.G3 ε P.C ∧ d.geometry.G4 ε P.C ∧ d.geometry.G5 ε P.C ∧ d.geometry.G6 P.C :=
  ⟨g3 d hc hcost hθ hlog hT,g4 d hc hcost hθ hlog hN hΓ,
    g5 d ((le_mul_of_one_le_left (zero_le_one.trans hc) (by norm_num : (1:ℝ) ≤ 6)).trans hcost) hM,
    g6 d ((trace_cost hc).trans hcost)⟩

end Curvature.Initial.SelectedCaps
