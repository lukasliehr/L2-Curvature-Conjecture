import Curvature.Registration.ReferenceSlab.Phase
import Curvature.Geometry.ObserverComparison.Vectors

/-!
# Optical lapse from the phase chart

The constant covector in phase coordinates is represented by the
unit angle. Evaluating it in the coordinate direction and then on
the actual spatial unit vector yields both bounds in (R3).
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration.UnitPhase

open Harmonic (X)
open Angular (Sphere)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
variable {terminal : Bool} {R : UnitSlab terminal} (P : UnitPhase R)
    {C η : ℝ} (θ : Sphere) (s : R.J) (x : X)

theorem spatial_normal :
    let p := (P.chart θ s).symm x
    ∃ U : TangentSpace S p, R.γ s p U U = 1 ∧ ∀ v : X,
      R.γ s p U (mfderiv S S (P.chart θ s).symm x v) =
        P.b θ p.val * ⟪(θ : X),v⟫ := by
  intro p
  let e := (P.chart θ s).symm
  obtain ⟨U,hU⟩ := P.tangent θ s p
  refine ⟨U,?_,?_⟩
  · rw [UnitSlab.γ,inducedField_apply,hU]
    exact P.unit _ _
  intro v
  let F : X → ℝ := innerSL ℝ (θ : X)
  have he : P.u θ ∘ R.j s ∘ e = F := by
    funext y
    simpa only [e,Function.comp_apply,Diffeomorph.apply_symm_apply] using!
      (P.chart_value θ s (e y)).symm
  have hd : MDifferentiable S A (R.j s) := (R.slab.level s).smooth.mdifferentiable (by simp)
  have hi := e.contMDiff.mdifferentiable (by simp)
  have hu := (Coarea.scalar_contMDiff (P.setting θ).smooth_u).mdifferentiable (by simp)
  have hf : mvfderiv (S) F x v = ⟪(θ : X),v⟫ := by
    let B : X →L[ℝ] ℝ := innerSL ℝ (θ : X)
    change mfderiv S 𝓘(ℝ,ℝ) B x v = _
    rw [mfderiv_eq_fderiv,B.fderiv]
    rfl
  have h := mfderiv_comp_apply x (hu ((R.j s ∘ e) x))
    ((hd.comp hi) x) v
  rw [he,mfderiv_comp_apply x (hd (e x)) (hi x)] at h
  let w := mfderiv S S e x v
  have heq : ⟪(θ : X),v⟫ = (P.b θ p.val)⁻¹ *
      R.g p.val (P.L θ p.val) (mfderiv S A (R.j s) p w) :=
    hf.symm.trans (h.trans (P.differential _ _ _))
  have hz : R.g p.val (R.T p.val) (mfderiv S A (R.j s) p w) = 0 :=
    R.C.metric.normal_orthogonal (R.slab.slab.dt_slice s p w)
  rw [L,map_add,add_apply,hz,zero_add] at heq
  rw [UnitSlab.γ,inducedField_apply,hU,heq,mul_inv_cancel_left₀ (P.positive θ p.val).ne']
  rfl

theorem b_bounds_at (hb : P.Bounds C η) (hC : 1 ≤ C) :
    let p := (P.chart θ s).symm x
    P.b θ p.val ≤ Real.sqrt C ∧ (P.b θ p.val)⁻¹ ≤ Real.sqrt C := by
  intro p
  obtain ⟨U,hU,hv⟩ := P.spatial_normal θ s x
  let e := (P.chart θ s).symm
  let D := e.mfderivToContinuousLinearEquiv (by simp) x
  have hu : ‖(θ : X)‖ = 1 := norm_eq_of_mem_sphere θ
  have hc : 0 < C := zero_lt_one.trans_le hC
  constructor
  · obtain ⟨B,hB⟩ := (R.slab.level s).spatial.exists_ortho p
    have hh : R.γ s p U (D (θ : X)) ^ 2 ≤ R.γ s p U U * R.γ s p (D (θ : X)) (D (θ : X)) :=
      hB.cauchy U (D (θ : X))
    have ht := (hb.metric θ s x (θ : X)).2
    rw [hu,one_pow,mul_one] at ht
    change R.γ s p U (mfderiv S S (P.chart θ s).symm x (θ : X)) ^ 2 ≤ _ at hh
    rw [hv,hU,one_mul,real_inner_self_eq_norm_sq,hu,one_pow,mul_one] at hh
    exact Real.le_sqrt_of_sq_le (hh.trans ht)
  · obtain ⟨v,hv'⟩ := (show ∃ v : X, D v = U from D.surjective U)
    have he := hv v
    change R.γ s p U (D v) = _ at he
    rw [hv',hU] at he
    have ht := (hb.metric θ s x v).1
    change C⁻¹ * ‖(v : X)‖^2 ≤ R.γ s p (D v) (D v) at ht
    rw [hv',hU,inv_mul_le_iff₀ hc,mul_one] at ht
    have hi := real_inner_le_norm (θ : X) (v : X)
    rw [hu,one_mul] at hi
    have hi' : (P.b θ p.val)⁻¹ = ⟪(θ : X),(v : X)⟫ := by
      apply mul_left_cancel₀ (P.positive θ p.val).ne'
      rw [mul_inv_cancel₀ (P.positive θ p.val).ne']
      exact he
    rw [hi']
    exact hi.trans (Real.le_sqrt_of_sq_le ht)

theorem b_bounds (hb : P.Bounds C η) (hC : 1 ≤ C) (p : R.M) :
    P.b θ p ≤ Real.sqrt C ∧ (P.b θ p)⁻¹ ≤ Real.sqrt C := by
  let r : R.J := ⟨R.τ p,R.slab.values p⟩
  let y : R.Slice r := ⟨p,rfl⟩
  have h := P.b_bounds_at θ r (P.chart θ r y) hb hC
  simpa only [Diffeomorph.symm_apply_apply] using h

end Curvature.Registration.UnitPhase
