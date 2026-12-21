import Curvature.Parabolic.Graph.Primitive.Equation
import Curvature.Parabolic.Graph.Reduction.Substitution

/-!
# The geometric primitive at zero displacement

For `sc:parabolic:geometric-reduction` specialize the substitution
at the original parameter. The graph height is the correction to
the translating plane. Its gradient is exactly the slope used to
evaluate the two shifted geometric coefficients.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Graph.Primitive
open Sobolev (Domain Hs axis)
open Coefficients (Q)
open SmoothGraph (Input arguments)
open SmoothGraph.Spatial (Orbit)
local notation "rep" => Hs.realRepresentative
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 6144
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 750000

variable {d : ℕ} {T : ℝ} {U : Input (Domain d) T}

theorem formula_zero (F : Reduction.Family d) (hu : Orbit F.Λ U)
    {l : Domain d} (hl : l ∈ F.Λ) (t : Icc 0 T) {u : H 5}
    (hu' : realLower (by norm_num : (4:ℝ) ≤ 5) 2 ℝ u = U (l,0) t) (x : Plane) :
    rep (formula F.subst (arguments U (l,0) t)) x =
      (∑ i, fderiv ℝ (fderiv ℝ (rep u)) x (axis i) (axis i)) +
      (∑ i, ∑ j, leading (F.g l) F.c t.val x (rep u x)
          (WithLp.toLp 2 fun k => fderiv ℝ (rep u) x (axis k)) i j *
        fderiv ℝ (fderiv ℝ (rep u)) x (axis i) (axis j)) +
      lower (F.g l) (F.k l) F.c t.val x (rep u x)
        (WithLp.toLp 2 fun k => fderiv ℝ (rep u) x (axis k)) := by
  have hp : (l,(0:Plane)) ∈ F.P := ⟨hl,mem_ball_self zero_lt_one⟩
  have hj := jetOf_value (by norm_num : (1:ℝ) < 4) (by norm_num : (4:ℝ)+1 ≤ 5) u x
  have hz : rep (Q u) x 0 = rep u x := hj.1
  have hs : Coefficients.slope (rep (Q u) x) =
      WithLp.toLp 2 (fun i : Fin 2 => fderiv ℝ (rep u) x (axis i)) := PiLp.ext hj.2
  rw [formula_value F.subst hu F.isOpen hp t hu' x,F.subst_apply hp]
  simp only [Coefficients.slice,Coefficients.pack_left,Coefficients.pack_right,
    Reduction.Family.A,Reduction.Family.B,Reduction.a_apply (F.data l hl),
    Reduction.b_apply (F.data l hl),add_zero,hz,hs]

end Curvature.Parabolic.Graph.Primitive
