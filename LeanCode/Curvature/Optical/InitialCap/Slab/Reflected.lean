import Curvature.Geometry.Current.OneForm
import Curvature.Initial.SignedChart.Sign
import Curvature.Optical.InitialCap.CapDefects
import Curvature.Optical.InitialCap.Cauchy
import Curvature.Optical.InitialCap.Expansion.Identities

/-!
# The slice of the reflected seed

For Theorem `st:a19-angular-cap:traces`. With the seed `-U(x,-ω)` the lapse and the projection at
`ω` are the original ones at `-ω`, and the normal is the negative of the original one. The antipodal
map is an isometry, so the round Hessian commutes with it. The Hilbert lengths do not depend on the
round frame, hence the three defects have the lengths of the original ones at `-ω`.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Inversion (Seed)
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (Mat form field)
open Sobolev (axis)
open Coercivity (radial)
open CapArea (frame)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "𝒜" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

/-! ## Hilbert lengths in any round frame -/

section Basis
variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [AddCommGroup E] [Module ℝ E] (B : LinearMap.BilinForm ℝ E)
  (b c : OrthonormalBasis (Fin 2) ℝ V)

/-- The diagonal sum of a form along a linear map does not depend on the orthonormal basis. -/
theorem form_basis (L : V →ₗ[ℝ] E) :
    ∑ i, B (L (b i)) (L (b i)) = ∑ i, B (L (c i)) (L (c i)) := by
  have hb : Observer.OrthoFrame (innerₗ V) b.toBasis :=
    fun i j => orthonormal_iff_ite.mp b.orthonormal i j
  have hc : Observer.OrthoFrame (innerₗ V) c.toBasis :=
    fun i j => orthonormal_iff_ite.mp c.orthonormal i j
  exact Current.sum_diagonal hb hc (B.compl₁₂ L L)

/-- The double sum for a map that is linear in both arguments. -/
theorem form_basis₂ {M : V → V → E} (h₁ : ∀ f, IsLinearMap ℝ fun e => M e f)
    (h₂ : ∀ e, IsLinearMap ℝ (M e)) :
    ∑ i, ∑ j, B (M (b i) (b j)) (M (b i) (b j)) =
      ∑ i, ∑ j, B (M (c i) (c j)) (M (c i) (c j)) := by
  have h (i : Fin 2) := form_basis B b c (h₂ (b i)).mk'
  have h' (j : Fin 2) := form_basis B b c (h₁ (c j)).mk'
  calc _ = ∑ i, ∑ j, B (M (b i) (c j)) (M (b i) (c j)) := Finset.sum_congr rfl fun i _ => h i
    _ = ∑ j, ∑ i, B (M (b i) (c j)) (M (b i) (c j)) := Finset.sum_comm
    _ = ∑ j, ∑ i, B (M (c i) (c j)) (M (c i) (c j)) := Finset.sum_congr rfl fun j _ => h' j
    _ = _ := Finset.sum_comm

end Basis

/-! ## Angular derivatives and the antipodal map -/

/-- The tangent planes at antipodal points are the same plane. -/
def turnPlane (w : Sphere) : planeAt w ≃ₗᵢ[ℝ] planeAt (-w) :=
  LinearIsometryEquiv.ofEq _ _ (SignedChart.plane_neg w).symm

theorem turnPlane_val (w : Sphere) (e : planeAt w) : (turnPlane w e).val = e.val :=
  LinearIsometryEquiv.coe_ofEq_apply _ e

section Angle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : Sphere → E) (w : Sphere)

private theorem fderiv_neg_arg {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : Ambient → G) (x : Ambient) :
    fderiv ℝ (fun y => f (-y)) x = -fderiv ℝ f (-x) := by
  have h := fderiv_comp_smul (f := f) (x := x) (-1 : ℝ)
  simpa only [neg_smul,one_smul] using h

/-- The round Hessian as a bilinear map on ambient vectors. -/
private def ambientHessian : Ambient →L[ℝ] Ambient →L[ℝ] E :=
  fderiv ℝ (fderiv ℝ (z ∘ radial)) w.val -
    (ContinuousLinearMap.compL ℝ Ambient Ambient E (fderiv ℝ (z ∘ radial) w.val)).comp
      (Coercivity.symbol w.val)

private theorem H_ambient (e f : planeAt w) :
    AngularChain.H z w e f = ambientHessian z w e.val f.val := rfl

theorem angle_linear : (∀ f, IsLinearMap ℝ fun e : planeAt w => AngularChain.H z w e f) ∧
    (∀ e : planeAt w, IsLinearMap ℝ (AngularChain.H z w e)) ∧
    IsLinearMap ℝ (AngularChain.d z w) := by
  refine ⟨fun f => ⟨fun a b => ?_,fun r a => ?_⟩,fun e => ⟨fun a b => ?_,fun r a => ?_⟩,
    ⟨fun a b => ?_,fun r a => ?_⟩⟩
  · rw [H_ambient,H_ambient,H_ambient,Submodule.coe_add,map_add,_root_.add_apply]
  · rw [H_ambient,H_ambient,Submodule.coe_smul,map_smul,_root_.smul_apply]
  · rw [H_ambient,H_ambient,H_ambient,Submodule.coe_add,map_add]
  · rw [H_ambient,H_ambient,Submodule.coe_smul,map_smul]
  · exact (fderiv ℝ (z ∘ radial) w.val).map_add a.val b.val
  · exact (fderiv ℝ (z ∘ radial) w.val).map_smul r a.val

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem radial_near : (fun q : Sphere => z (-q)) ∘ radial =ᶠ[𝓝 w.val]
    fun x => (z ∘ radial) (-x) := by
  filter_upwards [isOpen_ne.mem_nhds (ne_zero_of_mem_unit_sphere w)] with x hx
  change z (-radial x) = z (radial (-x))
  rw [SignedChart.radial_neg hx]

theorem d_antipode (e : planeAt w) : AngularChain.d (fun q => z (-q)) w e =
    -AngularChain.d z (-w) (turnPlane w e) := by
  rw [AngularChain.d,AngularChain.d,(radial_near z w).fderiv_eq,fderiv_neg_arg,turnPlane_val,
    coe_neg_sphere,_root_.neg_apply]

theorem H_antipode (e f : planeAt w) : AngularChain.H (fun q => z (-q)) w e f =
    AngularChain.H z (-w) (turnPlane w e) (turnPlane w f) := by
  have h₁ : fderiv ℝ ((fun q : Sphere => z (-q)) ∘ radial) =ᶠ[𝓝 w.val]
      fun x => -fderiv ℝ (z ∘ radial) (-x) := by
    filter_upwards [(radial_near z w).eventuallyEq_nhds] with x hx
    rw [hx.fderiv_eq,fderiv_neg_arg]
  have h₂ : fderiv ℝ (fderiv ℝ ((fun q : Sphere => z (-q)) ∘ radial)) w.val =
      fderiv ℝ (fderiv ℝ (z ∘ radial)) (-w.val) := by
    rw [h₁.fderiv_eq,fderiv_fun_neg,fderiv_neg_arg,neg_neg]
  rw [AngularChain.H,h₂,h₁.eq_of_nhds,AngularChain.H,turnPlane_val,turnPlane_val,coe_neg_sphere,
    Coercivity.symbol_apply,Coercivity.symbol_apply,_root_.neg_apply,smul_neg,map_neg]

end Angle

/-! ## The reflected slice -/

namespace Slice

/-- The slice with the seed `-U(x,-ω)`. -/
def reflect (C : Slice) : Slice :=
  { C with
    u := reflected C.u
    seed := by
      have h := SignedChart.smooth C.seed NormalData.minus
      rwa [NormalData.signed_minus] at h }

variable (C : Slice) (w : Sphere) (x : Ambient)

theorem reflect_differential : Dx C.reflect.u w x = -Dx C.u (-w) x :=
  fderiv_fun_neg

theorem reflect_gradient :
    (C.reflect.phys w).grad (C.reflect.phase w) x = -(C.phys (-w)).grad (C.phase (-w)) x := by
  change (field C.g x).inverse (Dx C.reflect.u w x) = -(field C.g x).inverse (Dx C.u (-w) x)
  rw [reflect_differential,map_neg]

theorem reflect_b : C.reflect.b w x = C.b (-w) x := by
  change (√(form (C.g x) ((C.reflect.phys w).grad (C.reflect.phase w) x)
    ((C.reflect.phys w).grad (C.reflect.phase w) x)))⁻¹ = _
  rw [reflect_gradient,map_neg (form (C.g x)),_root_.neg_apply,map_neg,neg_neg]
  rfl

theorem reflect_N : C.reflect.N w x = -C.N (-w) x := by
  change -(C.reflect.b w x • (C.reflect.phys w).grad (C.reflect.phase w) x) = _
  rw [reflect_b,reflect_gradient,smul_neg]
  rfl

theorem reflect_proj : C.reflect.proj w x = C.proj (-w) x := by
  ext1 v
  change v - form (C.g x) (C.reflect.N w x) v • C.reflect.N w x =
    v - form (C.g x) (C.N (-w) x) v • C.N (-w) x
  rw [reflect_N,map_neg (form (C.g x)),_root_.neg_apply,neg_smul,smul_neg,neg_neg]

end Slice
end Curvature.Optical.InitialCap
