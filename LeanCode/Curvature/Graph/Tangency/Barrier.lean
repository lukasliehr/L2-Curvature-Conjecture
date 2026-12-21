import Curvature.Graph.ExactH.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The exponential barrier in the tangency argument

For `sc:graph:tangency`, keep the outer boundary value of the
exponential in the comparison inequality. A constant translation
has no effect on either derivative of the barrier.
-/

open Filter Set Metric
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Graph.Tangency

open Sobolev (axis)
open RicciCoordinates (Mat)

def barrier (a : ℝ) (z x : X) := Real.exp (-a * ‖x-z‖^2)

def contraction (A : Mat 3) (f : X → ℝ) (x : X) :=
  ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ f) x (axis i) (axis j)

def quad (A : Mat 3) (v : X) := ∑ i, ∑ j, A i j * v i * v j

def tr (A : Mat 3) := ∑ i, A i i

theorem quad_pos {A : Mat 3} (ha : A.PosDef) {v : X} (hv : v ≠ 0) : 0 < quad A v := by
  have he := ha.dotProduct_mulVec_pos (show v.ofLp ≠ 0 from
    fun h => hv (congrArg (WithLp.toLp 2) h))
  rw [star_trivial] at he
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum] at he
  apply he.trans_eq
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem barrier_pos (a : ℝ) (z x : X) : 0 < barrier a z x := Real.exp_pos _

theorem barrier_le {a : ℝ} (ha : 0 < a) (z x : X) : barrier a z x ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _))

theorem barrier_smooth (a : ℝ) (z : X) : ContDiff ℝ ∞ (barrier a z) :=
  (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp

theorem barrier_deriv (a : ℝ) (z x : X) :
    HasFDerivAt (barrier a z) ((-2 * a * barrier a z x) • innerSL ℝ (x-z)) x := by
  have h := (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z).norm_sq.const_mul (-a)).exp
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [barrier,smul_apply,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    id_eq,innerSL_apply_apply,smul_eq_mul,two_smul]
  ring

theorem barrier_norm {a : ℝ} (ha : 0 < a) (z x : X) :
    ‖fderiv ℝ (barrier a z) x‖ ≤ 2 * a * barrier a z x * ‖x-z‖ := by
  rw [(barrier_deriv a z x).fderiv,norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,
    abs_of_pos ha,abs_of_pos (barrier_pos _ _ _),abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left
    ((innerSL ℝ).le_of_opNorm_le (norm_innerSL_le ℝ) (x-z) |>.trans_eq (one_mul _))
    (mul_nonneg (by positivity) (barrier_pos _ _ _).le)

theorem barrier_second (a : ℝ) (z x : X) (i j : Fin 3) :
    fderiv ℝ (fderiv ℝ (barrier a z)) x (axis i) (axis j) =
      barrier a z x * (4*a^2 * ((x-z) i * (x-z) j) - 2*a*(if i = j then 1 else 0)) := by
  let L : X →L[ℝ] X →L[ℝ] ℝ := innerSL ℝ
  have he : fderiv ℝ (barrier a z) = fun y => (-2*a*barrier a z y) • L (y-z) :=
    funext fun y => (barrier_deriv a z y).fderiv
  have hd := ((barrier_deriv a z x).const_mul (-2*a)).smul
    (L.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z))
  rw [he]
  have hv : fderiv ℝ (fun y => (-2*a*barrier a z y) • L (y-z)) x = _ := hd.fderiv
  rw [hv]
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    id_eq,ContinuousLinearMap.smulRight_apply,Function.comp_apply,L,innerSL_apply_apply,
    smul_eq_mul]
  have hl (u : X) (k : Fin 3) : L u (axis k) = u k := by
    change ⟪u,axis k⟫ = _
    simp [axis,EuclideanSpace.inner_single_right]
  change (-2*a*barrier a z x)*L (axis i) (axis j) +
    (-2*a*(-2*a*barrier a z x*L (x-z) (axis i))) * L (x-z) (axis j) = _
  rw [hl,hl,hl]
  have hi : axis i j = if i = j then 1 else 0 := by simp [axis,eq_comm]
  rw [hi]
  ring

theorem barrier_contraction (a : ℝ) (z x : X) (A : Mat 3) :
    contraction A (barrier a z) x =
      barrier a z x * (4*a^2 * quad A (x-z) - 2*a * tr A) := by
  have hh : tr A = ∑ i, ∑ j, A i j * (if i = j then 1 else 0) := by
    simp [tr,mul_ite]
  simp only [contraction,barrier_second,hh,quad,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Curvature.Graph.Tangency
