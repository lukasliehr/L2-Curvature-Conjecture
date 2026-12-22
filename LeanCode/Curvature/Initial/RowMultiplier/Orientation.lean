import Curvature.Initial.RowMultiplier.Power
import Curvature.Initial.RowDecomposition.Polynomial

/-!
# Placement of the complex conjugation

For a left spectral integral, conjugate the fixed ray. For a right
spectral integral, conjugate the pulse and the surviving symbol,
leaving the direction polynomial unchanged in both cases.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowMultiplier
open Angular (Sphere Space)
open StructuredSymbol (Pair)
open CapIncrements (evaluate omega)
open CapArea (frame)
open RowDecomposition (bulk qBound q_measurable)
open RowRadial (ray pulse b)
open Differentiate (unit)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

variable (P : Pair) {Q : Rows.Value} (hq : Rows.Polynomial Q) (f : P.pair.left.inputs)
    (g : P.pair.right.inputs)

local notation "L" => P.pair.left
local notation "R" => P.pair.right

theorem left_eq (Q : Rows.Value) (j : ℕ) (z : Sphere) (x : Space) :
    left P Q f g j z x = ∫ ξ in (L).spectral,
      kernel P L R f g z false (power P P.b j) x ξ * evaluate Q P x one_pos one_pos (unit ξ) z := by
  rw [left,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [kernel,oriented,Bool.false_eq_true,if_false]
  rw [left_power]
  ring

theorem right_eq (Q : Rows.Value) (j : ℕ) (w : Sphere) (x : Space) :
    right P Q f g j w x = ∫ ξ in (R).spectral,
      kernel P R L g f w true (power P P.c j) x ξ * evaluate Q P x one_pos one_pos w (unit ξ) := by
  rw [right,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [kernel,oriented,if_true]
  rw [star_mul,right_power]
  ring

private theorem section_measurable {F : Space → Sphere → Sphere → ℂ}
    (h : Measurable (fun t : Space × Sphere × Sphere => F t.1 t.2.1 t.2.2))
    (v z : Sphere) : Measurable (fun x => F x v z) := by
  let G := fun t : Space × Sphere × Sphere => F t.1 t.2.1 t.2.2
  change Measurable (G ∘ (fun x => (x,v,z)))
  exact h.comp (measurable_id.prodMk (measurable_const (a := (v,z))))

include hq

theorem left_section (z v : Sphere) :
    Measurable (fun x => evaluate Q P x one_pos one_pos v z) :=
  section_measurable (F := fun x => evaluate Q P x one_pos one_pos)
    (q_measurable P hq) v z

theorem right_section (w v : Sphere) :
    Measurable (fun x => evaluate Q P x one_pos one_pos w v) :=
  left_section P hq v w

local notation "U" => qBound hq P.caps.c P.C₁ P.c₀ P.c₁ P.c₂

theorem left_disk (hn : CapTests.NormalHessian P.G P.C₁)
    {z : Sphere} (hz : z ∈ (R).cap) (x : Space) :
    CapIncrements.Bound P.caps.c U (fun y => evaluate Q P x one_pos one_pos
      (omega P.caps (frame (L).center) y) z) :=
  (((CapIncrements.increments hq P.caps.c P.C₁ P.c₀ P.c₁ P.c₂).choose_spec.2
    P rfl rfl rfl rfl rfl hn x one_pos one_pos).1 (frame (L).center) z hz).coefficient

theorem right_disk (hn : CapTests.NormalHessian P.G P.C₁)
    {w : Sphere} (hw : w ∈ (L).cap) (x : Space) :
    CapIncrements.Bound P.caps.c U (fun y => evaluate Q P x one_pos one_pos
      w (omega P.caps (frame (R).center) y)) :=
  (((CapIncrements.increments hq P.caps.c P.C₁ P.c₀ P.c₁ P.c₂).choose_spec.2
    P rfl rfl rfl rfl rfl hn x one_pos one_pos).2 (frame (R).center) w hw).coefficient

end Curvature.Initial.RowMultiplier
