import Curvature.Initial.ForcedStrip.Angular.Basic

/-!
# Pointwise majorant for the first variation of θ

Lemma 49.23 (`st:initial-angular:first-T`). Keep the term from
differentiating the normal slots separate from the tangential
Riccati estimate. All vector and tensor lengths use the metric g.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstTheta

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (ricciLength)
open Norms (magnitude)
open Low (vectorSize)

variable (F : Phase) (g : Field) (w : Sphere) (d : Direction w) (x : Ambient)
local notation "N" => F.N g w
local notation "a" => F.a g w
local notation "G" => F.gradScalar g w (F.a g w)
local notation "W" => F.W w g d
local notation "v" => F.v w g d
local notation "T" => F.T₁ w g d
local notation "θ" => F.thetaArray g w

def tangentCost :=
  F.hessianLength g w v x + |v x| * F.hessianLength g w a x +
    (|F.q g w x| + magnitude g θ x) * magnitude g T x +
    vectorSize g W x * (F.tensorDLength g w θ x + ricciLength g x +
      F.vectorPLength g w G x + vectorSize g G x * magnitude g θ x)

def majorant :=
  F.tensorPLength g w T x + tangentCost F g w d x +
    magnitude g θ x * F.vectorDLength g w W x +
    magnitude g T x * F.vectorDLength g w N x

theorem tangentCost_lower :
    vectorSize g W x * F.tensorDLength g w θ x ≤ tangentCost F g w d x := by
  unfold tangentCost
  refine le_trans ?_ (le_add_of_nonneg_left ?_)
  · apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    refine le_trans (le_trans (le_add_of_nonneg_right (show 0 ≤ ricciLength g x from
      Real.sqrt_nonneg _)) (le_add_of_nonneg_right (show 0 ≤ F.vectorPLength g w G x from
        Real.sqrt_nonneg _))) ?_
    exact le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (Norms.length_nonneg _ _))
  · unfold Phase.hessianLength Continuity.norm₂ Norms.magnitude Norms.length
    positivity

theorem tangentCost_nonneg : 0 ≤ tangentCost F g w d x :=
  (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (tangentCost_lower F g w d x)

theorem majorant_nonneg : 0 ≤ majorant F g w d x :=
  add_nonneg (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (tangentCost_nonneg F g w d x))
    (mul_nonneg (Norms.length_nonneg _ _) (Real.sqrt_nonneg _)))
    (mul_nonneg (Norms.length_nonneg _ _) (Real.sqrt_nonneg _))

end Curvature.Initial.ForcedStrip.FirstTheta
