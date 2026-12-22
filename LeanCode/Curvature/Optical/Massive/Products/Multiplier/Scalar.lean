import Curvature.Optical.Massive.Data.Complex

/-!
# Scalar multiplication on the included lists

For part (4) of `st:a16-massive:products`, the complex product
is expressed in the two real copies of the given bundle.
Its bilinear operator norm is at most one, including for empty lists.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.Projection

open Sharp (X)
open Sharp.Frame (Leaf)
open Sobolev (Complexified)
open Sobolev.Complexified (embed ofPair)

variable {ι : Type*} [Fintype ι] {K : ℝ} {L : Leaf K} (p q : ι → ℕ)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "D" => Ambient (doubled p) (doubled q)

def scalar (e : W →ₗᵢ[ℝ] Complexified (Ambient p q)) : ℂ →L[ℝ] W →L[ℝ] D := by
  let B : ℂ →ₗ[ℝ] W →ₗ[ℝ] D := LinearMap.mk₂ ℝ
    (fun c w => (join p q).symm (c • e w))
    (fun c d w => by rw [add_smul,map_add])
    (fun a c w => by rw [smul_assoc,map_smul])
    (fun c v w => by rw [map_add,smul_add,map_add])
    (fun a c w => by rw [map_smul e,smul_comm c a,map_smul])
  refine B.mkContinuous₂ 1 fun c w => ?_
  change ‖(join p q).symm (c • e w)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map,norm_smul,LinearIsometry.norm_map,one_mul]

theorem scalar_apply (e : W →ₗᵢ[ℝ] Complexified (Ambient p q)) (z : ℂ) (w : W) :
    scalar p q e z w = (join p q).symm (z • e w) := rfl

theorem scalar_bound (e : W →ₗᵢ[ℝ] Complexified (Ambient p q)) :
    ‖scalar p q e‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one
  intro z w
  rw [scalar_apply,LinearIsometryEquiv.norm_map,norm_smul,LinearIsometry.norm_map,one_mul]

theorem real_bound : ‖ContinuousLinearMap.lsmul ℝ (E := Ambient p q) ℝ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one
  intro a u
  change ‖a • u‖ ≤ _
  rw [norm_smul,one_mul]

theorem scalar_real (z : ℂ) (v : Ambient p q) :
    scalar p q embed z v = pair p q (z.re • v) (z.im • v) := by
  rw [scalar_apply]
  apply (join p q).symm_apply_eq.mpr
  change z • embed v = ofPair (z.re • v) (z.im • v)
  conv_lhs => rw [← Complex.re_add_im z,add_smul,mul_comm _ Complex.I,mul_smul]
  simp only [Complex.coe_smul,ofPair,map_smul]

theorem scalar_complex (z : ℂ) (v : D) :
    scalar p q (join p q).toLinearIsometry z v =
      z.re • v + z.im • pair p q (-(part p q 1 v)) (part p q 0 v) := by
  rw [scalar_apply]
  apply (join p q).symm_apply_eq.mpr
  rw [map_add,map_smul,map_smul]
  change z • ofPair _ _ = z.re • ofPair (part p q 0 v) (part p q 1 v) +
    z.im • ofPair (-(part p q 1 v)) (part p q 0 v)
  conv_lhs => rw [← Complex.re_add_im z,add_smul,mul_smul,Complexified.I_smul_ofPair]
  simp only [Complex.coe_smul]

variable {p q} (R : Projection L p q)

theorem scalar_real_mem {x : X} {v : Ambient p q} (hv : v ∈ R.fibre x) (z : ℂ) :
    scalar p q embed z v ∈ R.complex.fibre x := by
  rw [scalar_real,R.complex_mem]
  exact ⟨(R.fibre x).smul_mem _ hv,(R.fibre x).smul_mem _ hv⟩

theorem scalar_complex_mem {x : X} {v : Ambient (doubled p) (doubled q)}
    (hv : v ∈ R.complex.fibre x) (z : ℂ) :
    scalar p q (join p q).toLinearIsometry z v ∈ R.complex.fibre x := by
  have hh : pair p q (part p q 0 v) (part p q 1 v) ∈ R.complex.fibre x :=
    (pair_parts p q v).symm ▸ hv
  obtain ⟨h₁,h₂⟩ := (R.complex_mem x _ _).mp hh
  rw [scalar_complex]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hv)
    (Submodule.smul_mem _ _ ((R.complex_mem x _ _).mpr ⟨Submodule.neg_mem _ h₂,h₁⟩))

end Curvature.Optical.Massive.Projection
