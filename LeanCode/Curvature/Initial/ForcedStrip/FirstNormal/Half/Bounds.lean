import Curvature.Initial.ForcedStrip.FirstNormal.Half.Product
import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.Closed
import Curvature.Initial.ForcedStrip.FirstNormal.Gradient.Second
import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Recovery

/-!
# Uniform coefficients and traces for the varying normal

For `st:initial-angular:W-bounds`, the trace inequality gives an
ordinary half-order bound on every leaf for both θ and the horizontal
lapse gradient. The derivative of N on the leaf is measured with its
full ambient output.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal.Half
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form field Mat)
open Continuity (frame length times)
open Low (vectorSize)
open Norms (leafH leafLp stripLp componentsH components magnitude mixedH mixedComponents
  mixedLp timeLp timeMeasure timeSup multiplier stripSup)
open Sobolev (sum_coord_axis axis)
open LapseMultipliers (scalar scalarSlot vector vectorIndex p reciprocal)
open Phase (coordinate)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

open VectorTrace (sharp tangent_normal_derivative magnitude_continuous)
open VectorTrace.Elliptic (covTwo_split normal_length)

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {s : ℝ} {x : Ambient} {V Z : Ambient → Ambient} {f : Ambient → ℝ}
    (H : Datum T CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)
    (hs : s ∈ times 2)

local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "a" => F.a g w
local notation "v" => F.v w g d
local notation "p₀" => p F g w
local notation "q" => F.q g w
local notation "Θ" => F.thetaArray g w
local notation "B" => (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d)
local notation "C₀" => ENNReal.ofReal CL
local notation "δ" => ENNReal.ofReal ε

include H

theorem normal_length_eq (hx : x ∈ F.S w) :
    F.vectorPLength g w N x = magnitude g Θ x := by
  have hp := H.ambient.data.positive
  have hn : F.shape g w x (N x) = 0 := by
    apply (RicciCoordinates.form_invertible (hp x).det_pos.ne').injective
    ext1 u
    rw [F.shape_pair hp,map_zero,zero_apply]
    exact (F.theta_normal hp w H.inverse hx u).1
  have ht (i : Fin 2) : F.vectorD g w N x (F.leafFrame g w x i) =
      F.shape g w x (F.leafFrame g w x i) :=
    (tangent_normal_derivative H hx _ (F.frame_du w g H.inverse hx i)).2
  rw [magnitude,← Real.sqrt_sq (Norms.length_nonneg _ _),covTwo_split H hx]
  simp only [← shape_eq H,hn,Phase.vectorPLength,ht]
  simp [length]

theorem normal_multiplier (w : Sphere) (hsmall : CL*ε ≤ 1/2) :
    multV F g w (F.N g w) ≤ 2 := by
  have hu : stripSup F w (vectorSize g (F.N g w)) ≤ 1 := by
    refine iSup₂_le fun x hx => ?_
    rw [vectorSize,normal_length H hx]
    simp
  have hd : timeSup (fun s => leafLp F g w s 2 (F.vectorPLength g w (F.N g w))) ≤ 1 := by
    refine le_trans ?_ ((theta_sup H w).trans ?_)
    · refine iSup₂_le fun s hs => le_iSup₂_of_le s hs ?_
      exact (eLpNorm_congr_ae (.of_forall fun y =>
        normal_length_eq H (F.mem w (z := (s,y)) ⟨hs,trivial⟩))).le
    rw [← ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
    exact ENNReal.ofReal_le_one.mpr (by linarith)
  exact (add_le_add hu hd).trans_eq (by norm_num)

theorem first_finite : B < ⊤ := by
  obtain ⟨h₁,h₂,h₃,_⟩ := H.closure_finite d
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨h₃,h₁⟩,h₂⟩

include hsmall

theorem theta_energy (w : Sphere) :
    F.energy g w (F.thetaArray g w) ≤ 9 * ENNReal.ofReal (CL*ε) := by
  have hc := magnitude_continuous H ((H.inverse.joint_thetaArray H.ambient).restrict w)
  have he := H.low.theta w
  unfold Low.thetaSize at he
  have hl := le_self_add.trans (le_self_add.trans he)
  have hu : stripLp F g w 2 (magnitude g (F.thetaArray g w)) ≤ 8 * ENNReal.ofReal (CL*ε) := by
    simpa using LapseMultipliers.bulk H hsmall (by decide : 0 < (2:ℕ)) hc
      (by simpa using hl : mixedLp F g w ⊤ (↑(2:ℕ)) (magnitude g (F.thetaArray g w)) ≤
        ENNReal.ofReal (CL*ε))
  exact (add_le_add hu (le_add_self.trans he)).trans_eq (by ring)

include hs

theorem theta_trace (w : Sphere) :
    componentsH F w s (1/2) (components (F.thetaArray g w)) ≤ 9 * C₀^2 * δ := by
  have he := theta_energy H hsmall w
  have ht := H.calculus.traces.trace w T.covariant _
    ((H.inverse.joint_thetaArray H.ambient).restrict w) (he.trans_lt (by finiteness))
  have hl : componentsH F w s (1/2) (components (F.thetaArray g w)) ≤
      F.traceNorm w (F.thetaArray g w) := le_iSup₂_of_le s hs le_rfl
  refine hl.trans (ht.trans ((mul_le_mul_right he _).trans_eq ?_))
  rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
  ring

theorem p_trace (w : Sphere) :
    sizeV F w s (p F g w) ≤ 29 * C₀^2 * δ := by
  rw [← vector_row]
  have hl : componentsH F w s (1/2) (components (vector ∘ p F g w)) ≤
      F.traceNorm w (vector ∘ p F g w) := le_iSup₂_of_le s hs le_rfl
  refine hl.trans ((LapseMultipliers.trace_bound H w hsmall).trans_eq ?_)
  rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
  ring

theorem v_multiplier :
    Leaf.coefficient g F w s (LapseMultipliers.coefficientField v) ≤ (1 + 12*C₀) * B := by
  rw [LapseMultipliers.scalar_coefficient H w hs (H.inverse.regular_v H.ambient d),add_mul,one_mul]
  have h₁ : F.A₁ w g d ≤ B := le_add_self.trans le_self_add
  refine add_le_add ?_ ((le_iSup₂_of_le s hs le_rfl).trans
    ((gradient_sup_aux H hsmall d).trans (mul_le_mul_right h₁ _)))
  have ht : stripSup F w v ≤ F.A₁ w g d :=
    le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
  refine (leaf_sup hs _).trans (le_trans ?_ (ht.trans h₁))
  exact iSup₂_le fun x hx => le_iSup₂_of_le x hx (by
    simp [← ofReal_norm])

end Curvature.Initial.ForcedStrip.FirstNormal.Half
