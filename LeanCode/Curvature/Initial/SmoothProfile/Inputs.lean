import Curvature.Initial.SmoothProfile.Derivatives
import Curvature.Initial.SmoothProfile.Result
import Curvature.Initial.PacketSobolev

/-!
# Sobolev and supremum input estimates at fixed direction
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ContDiff Topology Manifold Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SmoothProfile
open Angular (Sphere Space planeAt)
open CapArea (frame)
open Bounds (State)
open PacketInput (Parameters Input Word)
open Optical.NormalData (plus)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

open scoped ENNReal
open ForcedStrip.Low (symbolLength)

variable {P : Parameters} {ε : ℝ} (D : Input P ε) (w : Sphere)
def gradLog (x : Space) := D.geometry.gradLength (D.geometry.logA w) x
def hessLog := (D.geometry.phase w).realSize (D.geometry.logA w)

structure Inputs : Prop where
  metric : PacketSobolev.Result D D.metricError
  normal : PacketSobolev.Result D (D.normalError w)
  lapse : ∀ x, ‖D.graph.a w x - 1‖ ≤ P.C * ε
  angular : ∀ x, ‖D.angularError w x‖ ≤ P.C * ε
  angular_normal : eLpNorm (fderiv ℝ (D.angularError w)) 2 volume ≤
    ENNReal.ofReal (PacketSobolev.cost P.C * ε)
  angular_lapse : eLpNorm (fderiv ℝ (D.angularLapse w)) 2 volume ≤
    ENNReal.ofReal (PacketSobolev.cost P.C * ε)
  hess : eLpNorm (hessLog D w) 2 D.geometry.volumeG ≤ ENNReal.ofReal (P.C * ε)
  grad_two : eLpNorm (gradLog D w) 2 D.geometry.volumeG ≤ ENNReal.ofReal (P.C * ε)
  grad_four : eLpNorm (gradLog D w) 4 D.geometry.volumeG ≤ ENNReal.ofReal (P.C * ε)
  grad_leaf : D.geometry.traceSup w (gradLog D w) ≤ ENNReal.ofReal (P.C * ε)
  gamma : eLpNorm (symbolLength D.g) 4 D.geometry.volumeG ≤ ENNReal.ofReal (P.C * ε)

private theorem split {A B C : ℝ≥0∞} (h : A + B ≤ C) : A ≤ C ∧ B ≤ C :=
  ⟨le_self_add.trans h,le_add_self.trans h⟩

include D in
private theorem point {E : Type*} [NormedAddCommGroup E] {f : Space → E}
    (h : Bounds.sup f ≤ ENNReal.ofReal (P.C * ε)) (x : Space) : ‖f x‖ ≤ P.C * ε := by
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_pos P.pos D.size.1).le,ofReal_norm]
  exact (le_iSup (fun y => ‖f y‖ₑ) x).trans h

theorem inputs : Inputs D w := by
  obtain ⟨a,hal⟩ := split (D.estimates w)
  obtain ⟨b,han⟩ := split a
  obtain ⟨c,ha⟩ := split b
  obtain ⟨d,_⟩ := split c
  obtain ⟨e,hl⟩ := split d
  obtain ⟨hg,hn⟩ := split e
  have hh := (split (split (split (D.g3 w)).1).1).1
  obtain ⟨f,hΓ⟩ := split (D.g4 w)
  obtain ⟨ht,hf⟩ := split (split (split (split f).1).1).1
  exact ⟨PacketSobolev.second D (metric_error_smooth D) (metric_error_off D) hg,
    PacketSobolev.second D (normal_error_smooth D w) (normal_error_off D w) hn,
    point D hl,point D ha,
    PacketSobolev.first D (angular_error_smooth D w) (angular_error_off D w) han,
    PacketSobolev.first D (angular_lapse_smooth D w) (angular_lapse_off D w) hal,
    hh,ht,hf,D.g5 w,hΓ⟩

theorem error_cost (x : Space) :
    ‖Z D w x - State.flat w‖ ≤ (2*PacketSobolev.cost P.C + P.C) * ε := by
  have h := inputs D w
  exact (error_bound D w x).trans ((add_le_add (add_le_add (h.metric.value x) (h.lapse x))
    (h.normal.value x)).trans_eq (by ring))

theorem Y_cost (x : Space) (i : Fin 2) : ‖Y D w x i - Y₀ w i‖ ≤ 2*P.C * ε :=
  (Y_diff D w x i).trans ((add_le_add (D.pointwise w x).2.1
    ((inputs D w).angular x)).trans_eq (by ring))

theorem Y_le (x : Space) (i : Fin 2) : ‖Y D w x i‖ ≤ 3 := by
  have he := (norm_le_norm_sub_add (Y D w x i) (Y₀ w i)).trans
    (add_le_add (Y_cost D w x i) (Y₀_norm w i))
  linarith [D.bound]

end Curvature.Initial.SmoothProfile
