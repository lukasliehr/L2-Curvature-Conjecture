import Curvature.Einstein.CanonicalWave.Slice

/-!
# The clock normal in spacetime coordinates

For `st:einstein-a:canonical`(2b), the inverse row determines a smooth
unit timelike normal wherever the coefficients are admissible. It is
orthogonal to every spatial coordinate direction and has negative
pairing with the time coordinate vector.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.CanonicalData
open Sobolev (axis)

def normal (z : Sym 4) (μ : Fin 4) : ℝ :=
  -(Real.sqrt (-(z.val⁻¹ 0 0)))⁻¹ * z.val⁻¹ 0 μ

def pairing (z : Sym 4) (u v : X) : ℝ := u.ofLp ⬝ᵥ z.val *ᵥ v.ofLp

theorem pairing_axis (z : Sym 4) (i j : Fin 4) : pairing z (axis i) (axis j) = z.val i j := by
  change Pi.single i 1 ⬝ᵥ z.val *ᵥ Pi.single j 1 = _
  rw [mulVec_single_one,single_dotProduct,one_mul]
  rfl

theorem normal_smooth (μ : Fin 4) : ContDiffOn ℝ ∞ (fun z => normal z μ) admissible := by
  have hh : ContDiffOn ℝ ∞ (fun z : Sym 4 => Real.sqrt (-(z.val⁻¹ 0 0))) admissible :=
    ((inverse_entry_smooth 0 0).mono admissible_regular).neg.sqrt
      (fun z hz => (neg_pos.mpr hz.2.1).ne')
  exact (hh.inv (fun z hz => (Real.sqrt_pos.mpr (neg_pos.mpr hz.2.1)).ne')).neg.mul
    ((inverse_entry_smooth 0 μ).mono admissible_regular)

variable {z : Sym 4}

theorem normal_lower (hz : z ∈ regular) (j : Fin 4) :
    (∑ μ, z.val j μ * normal z μ) =
      -(Real.sqrt (-(z.val⁻¹ 0 0)))⁻¹ * (1 : Mat 4) j 0 := by
  have he := z.val.mul_nonsing_inv (z.val.isUnit_iff_isUnit_det.mp hz)
  rw [← he,Matrix.mul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => by
    rw [normal,(symm z).inv.apply μ 0,mul_left_comm]

theorem normal_orthogonal (hz : z ∈ regular) (i : Fin 3) :
    pairing z (axis i.succ) (WithLp.toLp 2 (normal z)) = 0 := by
  change Pi.single i.succ 1 ⬝ᵥ z.val *ᵥ normal z = _
  rw [single_dotProduct,one_mul]
  change (∑ μ, z.val i.succ μ * normal z μ) = _
  rw [normal_lower hz,Matrix.one_apply,if_neg (Fin.succ_ne_zero _),mul_zero]

theorem normal_reference (hz : z ∈ admissible) :
    pairing z (axis 0) (WithLp.toLp 2 (normal z)) < 0 := by
  change Pi.single (0:Fin 4) 1 ⬝ᵥ z.val *ᵥ normal z < _
  rw [single_dotProduct,one_mul]
  change (∑ μ, z.val 0 μ * normal z μ) < _
  rw [normal_lower (admissible_regular hz),Matrix.one_apply,if_pos rfl,mul_one]
  exact neg_neg_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hz.2.1)))

theorem normal_unit (hz : z ∈ admissible) :
    pairing z (WithLp.toLp 2 (normal z)) (WithLp.toLp 2 (normal z)) = -1 := by
  change (∑ i, normal z i * (∑ μ, z.val i μ * normal z μ)) = _
  simp only [normal_lower (admissible_regular hz),Matrix.one_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [normal]
  let a := -(z.val⁻¹ 0 0)
  have ha : 0 < a := neg_pos.mpr hz.2.1
  change -(Real.sqrt a)⁻¹ * z.val⁻¹ 0 0 * -(Real.sqrt a)⁻¹ = _
  rw [show z.val⁻¹ 0 0 = -a from (neg_neg _).symm]
  calc
    _ = -((Real.sqrt a)⁻¹ ^ 2 * a) := by ring
    _ = -1 := by rw [inv_pow,Real.sq_sqrt ha.le,inv_mul_cancel₀ ha.ne']

namespace Patch

variable {J : Time.Domain} {U : Set SpatialVector} {x : SpatialVector}
    {h k : Field} {g : X → Sym 4} (p : Patch U h k) (h₀ : (0:ℝ) ∈ J.carrier)
    (hd : HasData (patch J U) g (g₀ h) (g₁ h k))

include p h₀ hd

theorem reference (hx : x ∈ U) :
    pairing (g (point 0 x)) (axis 0) (axis 0) = -1 ∧
    ∀ i : Fin 3, pairing (g (point 0 x)) (axis 0) (axis i.succ) = 0 := by
  simp only [pairing_axis,(p.initial h₀ hd hx).1,block_zero,prepend_zero,prepend_succ,Pi.zero_apply,
    and_self_iff,forall_const]

theorem induced (hx : x ∈ U) (v w : SpatialVector) :
    pairing (g (point 0 x)) (point 0 v) (point 0 w) = v.ofLp ⬝ᵥ h x *ᵥ w.ofLp := by
  change prepend 0 v.ofLp ⬝ᵥ (g (point 0 x)).val *ᵥ prepend 0 w.ofLp = _
  rw [(p.initial h₀ hd hx).1,block_mulVec,prepend_dot]
  simp

theorem spacelike (hx : x ∈ U) (v : SpatialVector) (hv : v ≠ 0) :
    0 < pairing (g (point 0 x)) (point 0 v) (point 0 v) := by
  rw [p.induced h₀ hd hx]
  simpa only [star_trivial] using (p.positive _ hx).dotProduct_mulVec_pos
    (show v.ofLp ≠ 0 from fun e => hv (WithLp.ofLp_injective 2 e))

theorem normal_initial (hx : x ∈ U) : normal (g (point 0 x)) = Pi.single 0 1 := by
  funext μ
  cases μ using Fin.cases <;>
    simp [normal,(p.initial h₀ hd hx).2.1]

theorem future_initial (hx : x ∈ U) :
    pairing (g (point 0 x)) (WithLp.toLp 2 (normal (g (point 0 x)))) (axis 0) = -1 := by
  rw [p.normal_initial h₀ hd hx]
  exact (p.reference h₀ hd hx).1

theorem normal_derivative (hx : x ∈ U) (μ : Fin 4) :
    fderiv ℝ (fun y => normal (g (point 0 y)) μ) x = 0 := by
  have he : (fun y => normal (g (point 0 y)) μ) =ᶠ[𝓝 x] fun _ => (Pi.single (0:Fin 4) (1:ℝ) : Vec 4) μ := by
    filter_upwards [p.openSet.mem_nhds hx] with y hy using congrFun (p.normal_initial h₀ hd hy) μ
  rw [he.fderiv_eq (𝕜 := ℝ),fderiv_fun_const]
  rfl

end Patch
end Curvature.Einstein.CanonicalData
