import Curvature.Graph.ExactH.Jet

/-!
# Projection onto the future normal

In `st:graph-a:exact-H` the timelike reference vector fixes the
choice of sign. The normal component has negative square because
the removed tangential component has nonnegative square.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Graph
open Sobolev (axis)

variable {G : MetricField} {Z : WaveMap} {z : Param} {p : Slope}
    {O : Set Einstein.X} {V : Set Param} {Ω : Set X} {f : X → ℝ} {x : X}

theorem projected_orthogonal (hG : Chart.IsMetricOn G O) (hz : Z z ∈ O)
    (hp : (induced G Z z p).PosDef) (k : Fin 3) :
    G (Z z) (projected G Z z p) (tangent Z z p k) = 0 := by
  let h := induced G Z z p
  let c := fun j => G (Z z) (tangent Z z p j) (timeVector Z z)
  have he : G (Z z) (tangent Z z p k) (tangential G Z z p) =
      (h.mulVec (h⁻¹.mulVec c)) k := by
    simp only [tangential,map_sum,map_smul,smul_eq_mul,Matrix.mulVec,dotProduct,
      Finset.mul_sum,c,h]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),
    Matrix.one_mulVec] at he
  rw [hG.symm _ hz,projected,map_sub,he]
  exact sub_self _

theorem projected_square (hG : Chart.IsMetricOn G O) (hz : Z z ∈ O)
    (hp : (induced G Z z p).PosDef) :
    G (Z z) (projected G Z z p) (timeVector Z z) =
      G (Z z) (projected G Z z p) (projected G Z z p) ∧
    G (Z z) (projected G Z z p) (projected G Z z p) ≤
      G (Z z) (timeVector Z z) (timeVector Z z) := by
  let t := timeVector Z z
  let v := tangential G Z z p
  let n := projected G Z z p
  have ha : G (Z z) n v = 0 := by
    simp only [n,v,tangential,map_sum,map_smul,projected_orthogonal hG hz hp,
      smul_zero,Finset.sum_const_zero]
  have hb : G (Z z) v n = 0 := (hG.symm _ hz _ _).trans ha
  have he : t = n + v := (sub_add_cancel _ _).symm
  have hv : 0 ≤ G (Z z) v v := by
    let c := fun i => ∑ j, (induced G Z z p)⁻¹ i j * G (Z z) (tangent Z z p j) t
    have hc : v = ∑ i, c i • tangent Z z p i := by
      simp only [c,v,t,tangential,Finset.sum_smul]
    have hn := hp.posSemidef.dotProduct_mulVec_nonneg c
    rw [star_trivial] at hn
    rw [hc]
    simp only [map_sum (G (Z z)),sum_apply,
      map_smul (G (Z z)),smul_apply,smul_eq_mul]
    simp only [map_sum,map_smul,smul_eq_mul]
    refine hn.trans_eq (Finset.sum_congr rfl fun j _ => congrArg (c j * ·) ?_)
    change (∑ k, induced G Z z p j k * c k) = _
    exact Finset.sum_congr rfl fun k _ => mul_comm (induced G Z z p j k) (c k)
  change G (Z z) n t = G (Z z) n n ∧ G (Z z) n n ≤ G (Z z) t t
  rw [he,map_add (G (Z z)),add_apply,map_add,map_add,ha,hb]
  simp [hv]

theorem projected_negative (hG : Chart.IsMetricOn G O) (hz : Z z ∈ O)
    (ht : G (Z z) (timeVector Z z) (timeVector Z z) < 0)
    (hp : (induced G Z z p).PosDef) :
    G (Z z) (projected G Z z p) (projected G Z z p) < 0 :=
  (projected_square hG hz hp).2.trans_lt ht

theorem normal_orthogonal (hG : Chart.IsMetricOn G O) (hz : Z z ∈ O)
    (hp : (induced G Z z p).PosDef) (i : Fin 3) :
    G (Z z) (normal G Z z p) (tangent Z z p i) = 0 := by
  simp only [normal,map_smul,smul_apply,projected_orthogonal hG hz hp,smul_zero]

theorem normal_unit (hG : Chart.IsMetricOn G O) (hz : Z z ∈ O)
    (ht : G (Z z) (timeVector Z z) (timeVector Z z) < 0)
    (hp : (induced G Z z p).PosDef) : G (Z z) (normal G Z z p) (normal G Z z p) = -1 := by
  have hh := projected_negative hG hz ht hp
  simp only [normal,map_smul,smul_apply,smul_eq_mul]
  rw [← mul_assoc,← sq,inv_pow,Real.sq_sqrt (neg_nonneg.mpr hh.le),inv_neg,neg_mul,
    inv_mul_cancel₀ hh.ne]

theorem normal_future (hG : Chart.IsMetricOn G O) (hz : Z z ∈ O)
    (ht : G (Z z) (timeVector Z z) (timeVector Z z) < 0)
    (hp : (induced G Z z p).PosDef) : G (Z z) (normal G Z z p) (timeVector Z z) < 0 := by
  have hh := projected_negative hG hz ht hp
  simp only [normal,map_smul,smul_apply,smul_eq_mul,(projected_square hG hz hp).1]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hh))) hh

end Curvature.Graph
