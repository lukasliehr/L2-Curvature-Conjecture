import Curvature.Sharp.Frame.Tensor

/-!
# Splitting the new covector slot in the geometric tensor norm

The inverse metric acts on the coordinate slot. All remaining
slots use the moving orthonormal frame. This realizes the
bundle-valued form pairing by the mixed tensor contraction.
-/

open Filter MeasureTheory Set Module Bundle Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Bundle Manifold
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis)
open Heat.Plane (Comparable)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 750000
namespace Leaf
variable {K : ℝ} (L : Leaf K)
variable {r : ℕ}
open Sobolev (Complexified)
open Sobolev.Complexified (embed ofPair)

variable {p q : ℕ}

theorem dual_contraction (x : X) (α β : Dual ℝ X) :
    α ((L.flat x).symm β) = ∑ i, ∑ j, (L.P.matrix x)⁻¹ i j * (α (axis i) * β (axis j)) := by
  have he (i j) : basis.dualBasis i ((L.flat x).symm (basis.dualBasis j)) =
      (L.P.matrix x)⁻¹ i j := by
    rw [Tensor.inverse_entry basis (L.flat x) (L.P.symm x)]
    have hb (i : Fin 2) : basis i = axis i := by simp [basis,axis]
    simp only [hb]
    rfl
  have hh : β = ∑ j, β (axis j) • basis.dualBasis j := by
    ext1 v
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    simpa only [show ∀ j, basis j = axis j from fun j => by simp [basis,axis]] using
      (Tensor.evaluation_sum basis β v).symm
  rw [← Tensor.evaluation_sum basis α]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [hh]
  simp only [map_sum,map_smul,he,smul_eq_mul,Finset.mul_sum]
  rw [show basis i = axis i from by simp [basis,axis]]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem contraction (x : X) (W Z : Tensor X p (q+1)) :
    Tensor.metricPair (L.flat x) p (q+1) W Z =
      ∑ i, ∑ j, (L.P.matrix x)⁻¹ i j *
        Tensor.metricPair (L.flat x) p q (Tensor.insert 0 (axis i) W) (Tensor.insert 0 (axis j) Z) := by
  induction W using Tensor.induction basis with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add,LinearMap.add_apply,mul_add,Finset.sum_add_distrib,ha,hb]
  | smul c a ha =>
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,ha,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  | elem u α =>
    induction Z using Tensor.induction basis with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add,mul_add,Finset.sum_add_distrib,ha,hb]
    | smul c a ha =>
      simp only [map_smul,smul_eq_mul,ha,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    | elem v β =>
      simp only [Tensor.insert_elementary,map_smul,LinearMap.smul_apply,smul_eq_mul,
        Tensor.metricPair_elementary]
      rw [Fin.prod_univ_succAbove _ 0,L.dual_contraction]
      simp only [Finset.sum_mul,Finset.mul_sum,Function.comp_apply]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem formRows_pair (x : X) (W Z : X → Tensor X p (q+1)) :
    (L.P.formPair x (L.formRows W x) (L.formRows Z x)).re =
      Tensor.metricPair (L.flat x) p (q+1) (W x) (Z x) := by
  rw [L.contraction,Heat.Plane.Comparable.formPair]
  have hp (a : ℝ) (u v : ListSpace (p+q)) :
      ((a : ℂ) * ⟪embed v,embed u⟫_ℂ).re = a * ⟪u,v⟫_ℝ := by
    rw [Complexified.inner_embed,← Complex.ofReal_mul,Complex.ofReal_re,real_inner_comm]
  simp only [Complex.re_sum,L.formRows_apply,L.pairing]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    hp ((L.P.matrix x)⁻¹ i j)
      (components (L.e x) p q (Tensor.insert 0 (axis i) (W x)))
      (components (L.e x) p q (Tensor.insert 0 (axis j) (Z x)))

theorem formRows_cov {F : X → Tensor X p q} (hF : Regular F) :
    L.formRows (spatialGradient L.P F) = (L.bundle (p+q)).cov (L.pureSection (L.list F)) := by
  funext x i
  rw [L.formRows_apply,spatial_insert,L.spatial_apply hF,L.pureSection_cov]

theorem gradLength_eq {F : X → Tensor X p q} (hF : Regular F) (x : X) :
    L.gradLength (L.list F) x =
      Tensor.metricNorm (L.flat x) (spatialGradient L.P F x) := by
  have he : L.formRows (spatialGradient L.P F) x =
      fun i => embed (L.derivative (L.list F) x (axis i)) := by
    funext i
    rw [L.formRows_cov hF,L.pureSection_cov]
  rw [Tensor.metricNorm,← L.formRows_pair,← L.P.orthogonal_length,he,Real.sqrt_sq (norm_nonneg _)]
  rfl

end Leaf
end Curvature.Sharp.Frame
