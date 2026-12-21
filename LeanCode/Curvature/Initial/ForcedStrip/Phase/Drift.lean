import Curvature.Initial.ForcedStrip.Phase.Derivative

/-!
# Lapse, normal, and tangential drift at every level

For `st:initial-angular:setting` (S2), use the actual ambient
differential and the closed-interval chain rule. Neither endpoint
requires a limit prescription for the drift.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.S2
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane Label form_positive)
open RicciCoordinates (form)
open Continuity (box times)

variable {F : Phase} (h : S2 F) {g : Field} (hp : ∀ x, (g x).PosDef)
    (w : Sphere) {x : Ambient} {z : Label}

include hp

theorem form_gradient (F : Phase) (x : Ambient) : form (g x) (F.gradient g w x) = F.du w x :=
  (RicciCoordinates.form_invertible (hp x).det_pos.ne').self_apply_inverse _

omit hp in
theorem musical (_h : S2 F) (hp : ∀ x, (g x).PosDef) (w : Sphere)
    (_hx : x ∈ F.S w) (v : Ambient) : form (g x) (F.gradient g w x) v = F.du w x v :=
  DFunLike.congr_fun (form_gradient hp w F x) v

include h

theorem gradient_ne (hx : x ∈ F.S w) : F.gradient g w x ≠ 0 := by
  intro he
  have hh := form_gradient hp w F x
  rw [he,map_zero] at hh
  exact h.regular w x hx hh.symm

theorem gradient_pos (hx : x ∈ F.S w) :
    0 < form (g x) (F.gradient g w x) (F.gradient g w x) :=
  form_positive (hp _) (h.gradient_ne hp w hx)

theorem a_pos (hx : x ∈ F.S w) : 0 < F.a g w x :=
  inv_pos.mpr (Real.sqrt_pos.mpr (h.gradient_pos hp w hx))

theorem normal_du (hx : x ∈ F.S w) : F.du w x (F.N g w x) = (F.a g w x)⁻¹ := by
  have he := h.gradient_pos hp w hx
  have hh := Real.sqrt_pos.mpr he
  rw [Phase.N,map_smul,smul_eq_mul,← h.musical hp w hx,Phase.a,inv_inv,
    inv_mul_eq_iff_eq_mul₀ hh.ne',← sq,Real.sq_sqrt he.le]

theorem unit (hx : x ∈ F.S w) : form (g x) (F.N g w x) (F.N g w x) = 1 := by
  have hh : form (g x) (F.N g w x) = F.a g w x • F.du w x := by
    rw [Phase.N,map_smul,form_gradient hp]
  rw [hh,smul_apply,smul_eq_mul,h.normal_du hp w hx,
    mul_inv_cancel₀ (h.a_pos hp w hx).ne']

theorem drift_tangent (hx : x ∈ F.S w) : F.du w x (F.drift g w x) = 0 := by
  have hd := h.du_time w (F.labels_mem w hx)
  rw [F.X_labels w hx] at hd
  rw [Phase.drift,map_sub,hd,map_smul,smul_eq_mul,h.normal_du hp w hx,
    mul_inv_cancel₀ (h.a_pos hp w hx).ne',sub_self]

theorem drift (hz : z ∈ box 2) :
    HasDerivWithinAt (fun t => F.X w (t,z.2))
      (F.a g w (F.X w z) • F.N g w (F.X w z) + F.drift g w (F.X w z)) (times 2) z.1 ∧
    F.du w (F.X w z) (F.drift g w (F.X w z)) = 0 := by
  refine ⟨?_,h.drift_tangent hp w (F.mem w hz)⟩
  rw [Phase.drift,F.labels_X w hz,add_comm,sub_add_cancel]
  exact F.time_derivative w hz

end Curvature.Initial.ForcedStrip.S2
