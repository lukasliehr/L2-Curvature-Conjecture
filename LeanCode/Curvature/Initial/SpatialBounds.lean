import Curvature.Initial.SpatialBounds.Fields

/-!
# Spatial bounds on a regular graph

Definition `st:x3-067:spatial-bounds`. The two bootstrap sums use
the same ambient derivative interval as all the improved estimates.
Each upper bound on an extended norm sum is finite. Leaf supremum
norms use every slice, while the bulk infinity norms use metric
volume. The phase estimate is a consequence of the height bound.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SpatialBounds
open Parabolic.Graph (Field Ambient Label Φ labels)
open RicciCoordinates (Mat)
open Sobolev (axis)
open Continuity (times box region a Na low high bulk leafSup gradLength tangentLength thetaLength)
open Local (rotate)

def firstSum (b c : ℝ) (g : Field) (f dt : Label → ℝ) :=
  bulk b g f ⊤ (fun w => a g f dt w - 1) +
  leafSup b g f 2 (gradLength c g f dt) + bulk b g f 2 (tangentLength c g f dt) +
  bulk b g f 2 (thetaLength c g f dt) + leafSup b g f 2 (thetaSize c g f dt)

def secondSum (b c : ℝ) (g : Field) (f dt : Label → ℝ) :=
  leafSup b g f 4 (thetaSize c g f dt) + leafSup b g f 4 (vLength c g f dt) +
  bulk b g f 4 (Na c g f dt) + bulk b g f 6 (thetaSize c g f dt) +
  bulk b g f 6 (vLength c g f dt)

def thirdSum (b c : ℝ) (g : Field) (f dt : Label → ℝ) :=
  bulk b g f 2 (NvLength c g f dt) + bulk b g f 2 (DqLength c g f dt) +
  leafSup b g f 2 (fun w => a g f dt w - 1)

def geometricSum (b c : ℝ) (Q : Mat 3) (g₀ : Field) (f dt : Label → ℝ) :=
  let g := rotate Q g₀
  bulk b g f 2 (firstLength c g f dt) + bulk b g f 2 (secondLength c g f dt) +
  bulk b g f 4 (firstLength c g f dt) + componentSup Q g₀ f b +
  bulk b g f ⊤ (normalError g f) + metricSup g f b

structure NormBounds (b c : ℝ) (g : Field) (f dt : Label → ℝ) (ε D₀ CL : ℝ) : Prop where
  low_le : low b c g f dt ≤ ENNReal.ofReal (1/2 * D₀ * ε)
  high_le : high b c g f dt ≤ ENNReal.ofReal (1/4 * D₀^2 * ε)
  first : firstSum b c g f dt ≤ ENNReal.ofReal (CL * ε)
  second : secondSum b c g f dt ≤ ENNReal.ofReal (CL * ε)
  third : thirdSum b c g f dt ≤ ENNReal.ofReal (CL * ε)

structure Geometry (b c : ℝ) (Q : Mat 3) (g₀ : Field) (f dt : Label → ℝ)
    (ε CL CG : ℝ) : Prop where
  geometric : geometricSum b c Q g₀ f dt ≤ ENNReal.ofReal (CG * ε)
  pointwise : ∀ w ∈ box b, pointError (rotate Q g₀) f dt w ≤ CG * ε
  lapse : ∀ w ∈ box b, |a (rotate Q g₀) f dt w - 1| ≤ CL * ε
  metric_derivative : ∀ w ∈ box b, Bγ (rotate Q g₀) f w ≤ CG *
    (thetaSize c (rotate Q g₀) f dt w + partialLength (rotate Q g₀) (Φ f w))
  metric_bounds : BγSize (rotate Q g₀) f b ≤ ENNReal.ofReal (CG * ε)

structure Bounds (b c : ℝ) (Q : Mat 3) (g₀ : Field) (f dt : Label → ℝ)
    (ε D₀ CL CG : ℝ) : Prop where
  size_nonnegative : 0 ≤ ε
  bootstrap_positive : 0 < D₀
  local_positive : 0 < CL
  geometric_positive : 0 < CG
  norms : NormBounds b c (rotate Q g₀) f dt ε D₀ CL
  geometry : Geometry b c Q g₀ f dt ε CL CG

def phase (b : ℝ) (Q : Mat 3) (f : Label → ℝ) (x : Ambient) :=
  (labels (times b) f (euclideanOperator Qᵀ x)).1

variable {b c ε D₀ CL CG : ℝ} {Q : Mat 3} {g₀ : Field} {f dt : Label → ℝ}

theorem Geometry.height (h : Geometry b c Q g₀ f dt ε CL CG) (w : Label) (hw : w ∈ box b) :
    |f w - w.1| ≤ CG * ε :=
  (height_le_pointError (rotate Q g₀) f dt w).trans (h.pointwise w hw)

theorem Geometry.phase_bound (h : Geometry b c Q g₀ f dt ε CL CG)
    (hQ : Qᵀ * Q = 1) (hi : InjOn (Φ f) (box b))
    (x : Ambient) (hx : x ∈ euclideanOperator Q '' region b f) :
    |phase b Q f x - ⟪x,direction Q⟫| ≤ CG * ε := by
  obtain ⟨_,⟨w,hw,rfl⟩,rfl⟩ := hx
  have he : labels (times b) f (Φ f w) = w := hi.leftInvOn_invFunOn hw
  have hz : ⟪euclideanOperator Q (Φ f w),direction Q⟫ = f w :=
    Local.height_axis hQ rfl w.2 (f w)
  rw [phase,← euclideanOperator_mul,hQ,euclideanOperator_one,he,hz,abs_sub_comm]
  exact h.height w hw

theorem Bounds.finite (h : Bounds b c Q g₀ f dt ε D₀ CL CG) :
    low b c (rotate Q g₀) f dt < ⊤ ∧ high b c (rotate Q g₀) f dt < ⊤ ∧
    firstSum b c (rotate Q g₀) f dt < ⊤ ∧ secondSum b c (rotate Q g₀) f dt < ⊤ ∧
    thirdSum b c (rotate Q g₀) f dt < ⊤ ∧ geometricSum b c Q g₀ f dt < ⊤ ∧
    BγSize (rotate Q g₀) f b < ⊤ :=
  ⟨h.norms.low_le.trans_lt ENNReal.ofReal_lt_top,h.norms.high_le.trans_lt ENNReal.ofReal_lt_top,
   h.norms.first.trans_lt ENNReal.ofReal_lt_top,h.norms.second.trans_lt ENNReal.ofReal_lt_top,
   h.norms.third.trans_lt ENNReal.ofReal_lt_top,h.geometry.geometric.trans_lt ENNReal.ofReal_lt_top,
   h.geometry.metric_bounds.trans_lt ENNReal.ofReal_lt_top⟩

end Curvature.Initial.SpatialBounds
