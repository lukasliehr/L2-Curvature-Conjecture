import Curvature.Initial.NormalizedPrefix
import Curvature.Initial.SpatialBounds
import Curvature.Initial.Annulus.InputBounds

/-!
# Uniform spatial improvement witnesses

Definition `st:x3-067:improvement-witness`. One tuple of constants
works for all inputs of the fixed preparation. The pair is computed
from the selected joined fields of that very input. Positivity of its
real size is part of the normalized prefix's preparation bounds.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Improvement
open Extension.Classical (Choices Setup)
open RicciCoordinates (Mat)
open Annulus (Parameters CutoffInput)
open Local (rotate)
open Continuity (Incoming low high Bootstrap)

variable {c : Choices} {S : Setup c}

structure Witness (p : Parameters S) (C₀ D₀ CL CG εL : ℝ) : Prop where
  constant : 1 ≤ C₀
  bootstrap : 2 ≤ D₀
  local_bound : D₀^3 ≤ CL
  geometric : 1 ≤ CG
  threshold : εL ∈ Ioc (0:ℝ) 1
  geometric_small : CG * εL ≤ min (Parabolic.Continuation.Threshold.ε / 2) (1/4)
  local_small : CL * εL ≤ 1/8
  improve : ∀ D : CutoffInput p, D.d.η.toReal ≤ εL →
    ∀ (Q : Mat 3) {s : WithTop ℝ} (u : Incoming (rotate Q D.g) (rotate Q D.k) s) (b : ℝ)
      (hp : NormalizedPrefix C₀ D.d.η.toReal D.g D.k Q u b),
    low b hp.prefix.cap (rotate Q D.g) u.solution.f u.solution.dt ≤
      ENNReal.ofReal (D₀ * D.d.η.toReal) →
    high b hp.prefix.cap (rotate Q D.g) u.solution.f u.solution.dt ≤
      ENNReal.ofReal (D₀^2 * D.d.η.toReal) →
    SpatialBounds.Bounds b hp.prefix.cap Q D.g u.solution.f u.solution.dt
      D.d.η.toReal D₀ CL CG

namespace Witness

variable {p : Parameters S} {C₀ D₀ CL CG εL : ℝ}
    (h : Witness p C₀ D₀ CL CG εL)

include h

theorem D_one : 1 ≤ D₀ := one_le_two.trans h.bootstrap

theorem CL_one : 1 ≤ CL := (one_le_pow₀ h.D_one).trans h.local_bound

theorem apply_boot {D : CutoffInput p} (hD : D.d.η.toReal ≤ εL)
    {Q : Mat 3} {s : WithTop ℝ} {u : Incoming (rotate Q D.g) (rotate Q D.k) s} {b : ℝ}
    (hp : NormalizedPrefix C₀ D.d.η.toReal D.g D.k Q u b)
    (hb : Bootstrap u D.d.η.toReal D₀ b) :
    SpatialBounds.Bounds b hp.prefix.cap Q D.g u.solution.f u.solution.dt
      D.d.η.toReal D₀ CL CG :=
  h.improve D hD Q u b hp hb.first hb.second

theorem geometry_small {r : ℝ} (hr : r ≤ εL) :
    CG * r ≤ Parabolic.Continuation.Threshold.ε / 2 ∧ CG * r ≤ 1/4 :=
  le_min_iff.mp ((mul_le_mul_of_nonneg_left hr (zero_le_one.trans h.geometric)).trans
    h.geometric_small)

theorem lapse_small {r : ℝ} (hr : r ≤ εL) : CL * r ≤ 1/8 :=
  (mul_le_mul_of_nonneg_left hr (zero_le_one.trans h.CL_one)).trans h.local_small

end Witness
end Curvature.Initial.Improvement
