import Curvature.Initial.PhysicalSeed.Core
import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Norm

/-!
# Physical norm of the signed initial covector
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PhysicalSeed
open Angular (Sphere Space)
open Parabolic.Graph (Field)
open Inversion (Seed Sign p q c)
open Optical (Dx Dxx phaseMap PhaseSpace)
open Optical.NormalData (ChartBounds signed signs plus minus column column_apply column_norm)
open RicciCoordinates (form field)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {g h : Field} {u : Seed} {K : ℝ} {w : Sphere} {x : Space}

open Continuity (length)
open ForcedStrip.VectorTrace.Elliptic (form_le)

variable (σ : Sign) (H : Bounds.Regular g (p u σ)) (w : Sphere) (x : Space)

include H

theorem gradient (v : Space) :
    form (g x) (H.cartesian.grad (H.phase w).u x) v = Dx (p u σ) w x v :=
  H.cartesian.gradient_pair (mem_univ x) _ v

theorem raised :
    H.cartesian.grad (H.phase w).u x = euclideanOperator (g x)⁻¹ (q u σ (x,w)) := by
  have hp := H.metric.positive x
  apply (RicciCoordinates.form_invertible hp.det_pos.ne').injective
  apply ContinuousLinearMap.ext
  intro v
  rw [gradient σ H w x,RicciCoordinates.form_symm
    (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian),Parabolic.Graph.form_inner,
    ← euclideanOperator_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),
    euclideanOperator_one,real_inner_comm]
  exact (column_apply ..).symm

theorem norm_eq :
    c g u σ (x,w) = length (g x) (H.cartesian.grad (H.phase w).u x) := by
  unfold c Inversion.square length
  rw [gradient σ H w x,raised σ H w x,Parabolic.Graph.form_inner]
  exact congrArg Real.sqrt (column_apply ..)

theorem speed_bound (hg : ∀ v, form (g x) v v ≤ 2 * ‖v‖^2) :
    ‖Dx (p u σ) w x‖ ≤ c g u σ (x,w) * √2 := by
  rw [norm_eq σ H w x]
  have hc : 0 ≤ length (g x) (H.cartesian.grad (H.phase w).u x) := Real.sqrt_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [Real.norm_eq_abs,← gradient σ H w x,mul_assoc]
  refine (form_le (H.metric.positive x) _ _).trans (mul_le_mul_of_nonneg_left ?_ hc)
  rw [length,Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact ⟨by positivity,hg v⟩

theorem speed_lower (hg : ∀ v, form (g x) v v ≤ 2 * ‖v‖^2)
    (hd : 3/4 ≤ ‖Dx (p u σ) w x‖) : 3/(4*√2) ≤ c g u σ (x,w) := by
  rw [show 3/(4*√2) = 3/4/√2 by ring,div_le_iff₀ (by positivity)]
  exact hd.trans (speed_bound σ H w x hg)

theorem speed_pos : 0 < c g u σ (x,w) := by
  rw [norm_eq σ H w x]
  exact Real.sqrt_pos.mpr (Parabolic.Graph.form_positive (H.metric.positive _)
    ((H.phase w).nonzero x (mem_univ x)))

theorem lapse : H.a w x = (c g u σ (x,w))⁻¹ := by
  rw [norm_eq σ H w x]
  rfl

theorem normal :
    H.N w x = (c g u σ (x,w))⁻¹ • H.cartesian.grad (H.phase w).u x := by
  rw [← lapse σ H w x]
  rfl

end Curvature.Initial.PhysicalSeed
