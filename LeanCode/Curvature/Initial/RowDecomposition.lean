import Curvature.Initial.RowDecomposition.Bulk
import Curvature.Initial.RowDecomposition.Identity
import Curvature.Initial.RowDecomposition.Admissible

/-!
# Bulk and trace decomposition of an admissible row

For `st:fd084-1:integrate-row`, keep both powers exactly as supplied
by the row. The second term is zero for products on one side. For
opposite sides, move the frozen field to the right and retain the
increment on its own phase. Both terms have the same polynomial.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowDecomposition
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open StructuredSymbol (Pair)
open Rows (Side Kind Low High)
open Rows.Side Rows.Kind
open Sobolev (classicalGradient axis)
open RowFields (weight factor low high scaled frozen increment side symbol)
open CapIncrements (evaluate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

def cost (C₁ Ctr c : ℝ) := budget (RowFields.cost C₁ Ctr c)

theorem cost_one (C₁ Ctr c : ℝ) : 1 ≤ cost C₁ Ctr c :=
  budget_one (RowFields.cost_one ..)

theorem zero_term (P : Pair) (C : ℝ) : Term P C 0 0 := by
  have hh : bounded 0 := ⟨measurable_const,0,le_rfl,fun _ => (norm_zero : ‖(0:ℂ)‖ = 0).le⟩
  refine ⟨hh,hh,fun w z x _ => zero_mul _,.inr (.inr ?_)⟩
  intro w _ z _
  simp [DiagonalCaps.Geometry.traceSup]

private theorem single {P : Pair} {C : ℝ} {f g : FieldFn} {R : Rows.Row}
    (h : Term P C f g)
    (he : ∀ (x : Ambient) (w z : Sphere),
      bulk P left R.b.1 w x * bulk P right R.b.2 z x * raw P R.piece x w z = f w x * g z x) :
    Split P C R := by
  refine ⟨f,g,0,0,h,zero_term ..,fun x w z => ?_⟩
  rw [row_eq,coefficient,coefficient]
  simp only [Pi.zero_apply,mul_zero,add_zero]
  rw [mul_assoc _ (f w x) (g z x),← he x w z]
  ring

theorem split {P : Pair} {K : ℝ} (H : RowFields.Result P K) (R : Rows.Row) :
    Split P (budget K) R := by
  have hk := zero_le_one.trans H.one
  have hk' : 2*K^2 ≤ budget K := by unfold budget; nlinarith [sq_nonneg K]
  obtain ⟨h₁,h₂⟩ := R.exponents
  obtain ⟨q,hq,b,e,h⟩ := R
  change b.1 ≤ 1 at h₁
  change b.2 ≤ 1 at h₂
  cases e with
  | second s a =>
    cases s
    · refine single (plain_right h₂ (H.second_regular left a) (fun _ hw => H.high left a hw)
        (one_budget H) hk (one_power P h)) ?_
      intro x w z
      simp only [raw,RowFields.angle,Pi.mul_apply]
      ring
    refine single (plain_left h₁ (H.second_regular right a) (fun _ hw => H.high right a hw)
      (one_budget H) hk (one_power P h)) ?_
    intro x w z
    simp only [raw,RowFields.angle,Pi.mul_apply]
    ring
  | same s a c =>
    have hr := Regular_mul (H.first_regular s a) (H.first_regular s c)
    cases s
    · refine single (plain_right h₂ hr (fun _ hw => same_estimate H left a c hw)
        hk' (sq_nonneg K) (same_power P h)) ?_
      intro x w z
      simp only [raw,RowFields.angle,Pi.mul_apply]
      ring
    refine single (plain_left h₁ hr (fun _ hw => same_estimate H right a c hw)
      hk' (sq_nonneg K) (same_power P h)) ?_
    intro x w z
    simp only [raw,RowFields.angle,Pi.mul_apply]
    ring
  | cross a c =>
    refine ⟨_,_,_,_,frozen_term H a c h₁ h,trace_term H a c h,fun x w z => ?_⟩
    rw [row_eq,coefficient,coefficient]
    simp only [raw,Pi.mul_apply,increment,Pi.sub_apply]
    ring

theorem decompose (P : Pair) (R : Rows.Row) :
    Split P (cost P.C₁ P.Ctr P.caps.c) R :=
  split (RowFields.result P) R

end Curvature.Initial.RowDecomposition
