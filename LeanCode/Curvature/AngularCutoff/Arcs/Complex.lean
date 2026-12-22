import Curvature.AngularCutoff.Arcs.Real

/-!
# Complex scalars and tangent fields on the round sphere

For `st:fm115-1:spherical-arcs`. A complex tangent field is a map to complex
three-space whose bilinear product with the position vanishes. The round
gradient, connection and divergence are extended complex linearly from their
real and imaginary parts. With `P_z = 1 - z zᵀ` they are the projected
derivatives of arbitrary ambient extensions.
-/

open Filter Metric Set Manifold IsManifold Bundle Module
open scoped ContDiff Manifold RealInnerProductSpace Topology ComplexConjugate
noncomputable section

namespace Curvature.AngularCutoff.Arcs
open Angular (Sphere Space ChartPlane planeAt planeAt_eq identifyPlane tangentIncl)
open Dispersive (angularD angularD_comp angularGradient angularGradient_pair)
open Initial.CapArea (project)
open Initial.Coercivity (project_apply)
open Initial.RoundConnection (cartesian)
open Coarea.Polar (roundMetric round_riemannian)

local notation "I" => (𝓡 2)
local notation "R" => round_riemannian.toSmoothMetric

/-- Cartesian components of complex vectors in three-space. -/
abbrev CSpace := EuclideanSpace ℂ (Fin 3)

def rePart : CSpace →L[ℝ] Space := LinearMap.toContinuousLinearMap
  { toFun := fun X => WithLp.toLp 2 fun i => (X i).re
    map_add' := fun _ _ => by ext i; simp
    map_smul' := fun _ _ => by ext i; simp }

def imPart : CSpace →L[ℝ] Space := LinearMap.toContinuousLinearMap
  { toFun := fun X => WithLp.toLp 2 fun i => (X i).im
    map_add' := fun _ _ => by ext i; simp
    map_smul' := fun _ _ => by ext i; simp }

@[simp] theorem rePart_apply (X : CSpace) (i : Fin 3) : rePart X i = (X i).re := rfl

@[simp] theorem imPart_apply (X : CSpace) (i : Fin 3) : imPart X i = (X i).im := rfl

/-- The complex vector with the given real and imaginary parts. -/
def join (a b : Space) : CSpace := WithLp.toLp 2 fun i => (a i : ℂ) + Complex.I * (b i : ℂ)

@[simp] theorem join_apply (a b : Space) (i : Fin 3) :
    join a b i = (a i : ℂ) + Complex.I * (b i : ℂ) := rfl

theorem join_parts (X : CSpace) : join (rePart X) (imPart X) = X := by
  ext i
  rw [join_apply, rePart_apply, imPart_apply, mul_comm, Complex.re_add_im]

/-- The matrix `P_z = 1 - z zᵀ`, acting on complex vectors. -/
def tangentMatrix (z : Space) : Matrix (Fin 3) (Fin 3) ℂ :=
  1 - Matrix.vecMulVec (fun i => (z i : ℂ)) fun i => (z i : ℂ)

theorem tangentMatrix_mulVec (z : Space) (X : Fin 3 → ℂ) (i : Fin 3) :
    (tangentMatrix z).mulVec X i = X i - (z i : ℂ) * ∑ j, (z j : ℂ) * X j := by
  rw [tangentMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
  simp [dotProduct, mul_comm]

/-- The matrix acts on complex vectors as the real tangent projection does. -/
theorem tangentMatrix_join (z : Sphere) (a b : Space) :
    (tangentMatrix z.val).mulVec (join a b) =
      join (project z a).val (project z b).val := by
  funext i
  rw [tangentMatrix_mulVec, join_apply, project_apply, project_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    join_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  push_cast
  ring

variable {z : Sphere}

/-! ### Scalars -/

/-- The round gradient of a complex scalar, extended complex linearly. -/
def grad (u : Sphere → ℂ) (z : Sphere) : CSpace :=
  join (angularGradient (fun w => (u w).re) z).val (angularGradient (fun w => (u w).im) z).val

theorem fderiv_clm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {U : Space → F} {x : Space}
    (hU : DifferentiableAt ℝ U x) (v : Space) :
    fderiv ℝ (fun y => L (U y)) x v = L (fderiv ℝ U x v) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp x hU.hasFDerivAt).fderiv v

/-- Components of the intrinsic gradient through any ambient extension. -/
theorem grad_component {u : Sphere → ℂ} {U : Space → ℂ} (hU : DifferentiableAt ℝ U z.val)
    (he : ∀ᶠ w : Sphere in 𝓝 z, U w.val = u w) (i : Fin 3) :
    grad u z i = fderiv ℝ U z.val (project z (EuclideanSpace.single i 1)).val := by
  have h₁ := gradient_component (f := fun w => (u w).re) (U := fun x => Complex.reCLM (U x))
    (Complex.reCLM.differentiableAt.comp _ hU) (he.mono fun w hw => by rw [hw]; rfl)
    (EuclideanSpace.single i 1)
  have h₂ := gradient_component (f := fun w => (u w).im) (U := fun x => Complex.imCLM (U x))
    (Complex.imCLM.differentiableAt.comp _ hU) (he.mono fun w hw => by rw [hw]; rfl)
    (EuclideanSpace.single i 1)
  rw [real_inner_comm, EuclideanSpace.inner_single_left, map_one, one_mul, fderiv_clm _ hU]
    at h₁ h₂
  rw [grad, join_apply, h₁, h₂, mul_comm]
  exact Complex.re_add_im _

/-- `∇u = P_z ∇ũ` for every ambient extension `ũ` of the scalar near `z`. -/
theorem grad_ambient {u : Sphere → ℂ} {U : Space → ℂ} (hU : DifferentiableAt ℝ U z.val)
    (he : ∀ᶠ w : Sphere in 𝓝 z, U w.val = u w) :
    (grad u z).ofLp = (tangentMatrix z.val).mulVec
      fun i => fderiv ℝ U z.val (EuclideanSpace.single i 1) := by
  funext i
  have hz (L : Space →L[ℝ] ℂ) (x : Space) :
      L x = ∑ j, (x j : ℂ) * L (EuclideanSpace.single j 1) := by
    have h : x = ∑ j, x j • EuclideanSpace.single j (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [h, map_sum]
    simp only [map_smul, Complex.real_smul]
  rw [grad_component hU he, tangentMatrix_mulVec, project_apply, map_sub, map_smul,
    real_inner_comm, EuclideanSpace.inner_single_left, map_one, one_mul, hz _ z.val,
    Complex.real_smul]

/-! ### Fields -/

/-- Complex tangent fields in Cartesian components. The product is bilinear. -/
def Tangential (X : Sphere → CSpace) : Prop := ∀ w : Sphere, ∑ i, (w.val i : ℂ) * X w i = 0

variable {X : Sphere → CSpace}

theorem Tangential.parts (hX : Tangential X) (w : Sphere) :
    ⟪w.val, rePart (X w)⟫ = 0 ∧ ⟪w.val, imPart (X w)⟫ = 0 := by
  have h := hX w
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.im h
  simp only [Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.zero_re, Complex.zero_im] at h₁ h₂
  constructor
  · simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, rePart_apply, mul_comm] using h₁
  · simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, imPart_apply, mul_comm] using h₂

/-- The real and imaginary parts as sections of the tangent bundle. -/
def reField (X : Sphere → CSpace) : TangentField ChartPlane Sphere := field fun w => rePart (X w)

def imField (X : Sphere → CSpace) : TangentField ChartPlane Sphere := field fun w => imPart (X w)

theorem parts_smooth {n : ℕ∞ω} (hn : n ≤ ∞) (hX : ContMDiff I 𝓘(ℝ, CSpace) n X) :
    ContMDiff I (I).tangent n (T% (reField X)) ∧ ContMDiff I (I).tangent n (T% (imField X)) :=
  ⟨field_smooth hn (rePart.contDiff.contMDiff.comp hX),
    field_smooth hn (imPart.contDiff.contMDiff.comp hX)⟩

/-- The round Levi-Civita derivative, extended complex linearly in the field. -/
def nabla (X : Sphere → CSpace) (z : Sphere) (v : TangentSpace I z) : CSpace :=
  join (tangentIncl z ((R).vectorDerivative (reField X) z v))
    (tangentIncl z ((R).vectorDerivative (imField X) z v))

/-- The round divergence, extended complex linearly. -/
def div (X : Sphere → CSpace) (z : Sphere) : ℂ :=
  ((R).divergence (reField X) z : ℂ) + Complex.I * ((R).divergence (imField X) z : ℂ)

variable {V : Space → CSpace}

private theorem part_extension (hX : Tangential X) (he : ∀ᶠ w : Sphere in 𝓝 z, V w.val = X w) :
    (∀ᶠ w : Sphere in 𝓝 z, rePart (V w.val) = cartesian (reField X) w) ∧
    ∀ᶠ w : Sphere in 𝓝 z, imPart (V w.val) = cartesian (imField X) w := by
  rw [reField, imField, cartesian_field fun w => (hX.parts w).1,
    cartesian_field fun w => (hX.parts w).2]
  exact ⟨he.mono fun w hw => by rw [hw], he.mono fun w hw => by rw [hw]⟩

/-- The round connection is the projection `P_z` of the ambient derivative. -/
theorem nabla_ambient (hX : Tangential X) (hs : ContMDiff I 𝓘(ℝ, CSpace) 1 X)
    (hV : DifferentiableAt ℝ V z.val) (he : ∀ᶠ w : Sphere in 𝓝 z, V w.val = X w)
    (v : TangentSpace I z) :
    (nabla X z v).ofLp =
      (tangentMatrix z.val).mulVec (fderiv ℝ V z.val (tangentIncl z v)) := by
  obtain ⟨h₁, h₂⟩ := parts_smooth (by simp) hs
  obtain ⟨e₁, e₂⟩ := part_extension hX he
  have c₁ := congrArg Subtype.val (connection_ambient (V := fun x => rePart (V x))
    ((h₁ z).mdifferentiableAt one_ne_zero) (rePart.differentiableAt.comp _ hV) e₁ v)
  have c₂ := congrArg Subtype.val (connection_ambient (V := fun x => imPart (V x))
    ((h₂ z).mdifferentiableAt one_ne_zero) (imPart.differentiableAt.comp _ hV) e₂ v)
  rw [Angular.identifyPlane_coe, fderiv_clm _ hV] at c₁ c₂
  rw [nabla, c₁, c₂, ← tangentMatrix_join, join_parts]

/-- `div X = tr (P_z DX̃)` for every ambient extension `X̃` of the field near `z`. -/
theorem div_ambient (hX : Tangential X) (hs : ContMDiff I 𝓘(ℝ, CSpace) 1 X)
    (hV : DifferentiableAt ℝ V z.val) (he : ∀ᶠ w : Sphere in 𝓝 z, V w.val = X w) :
    div X z = Matrix.trace (tangentMatrix z.val *
      Matrix.of fun i j => fderiv ℝ V z.val (EuclideanSpace.single j 1) i) := by
  obtain ⟨h₁, h₂⟩ := parts_smooth (by simp) hs
  obtain ⟨e₁, e₂⟩ := part_extension hX he
  have c₁ := divergence_ambient (V := fun x => rePart (V x))
    ((h₁ z).mdifferentiableAt one_ne_zero) (rePart.differentiableAt.comp _ hV) e₁
  have c₂ := divergence_ambient (V := fun x => imPart (V x))
    ((h₂ z).mdifferentiableAt one_ne_zero) (imPart.differentiableAt.comp _ hV) e₂
  simp only [fderiv_clm _ hV] at c₁ c₂
  rw [div, c₁, c₂, Matrix.trace]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (tangentMatrix_join z
    (rePart (fderiv ℝ V z.val (EuclideanSpace.single i 1)))
    (imPart (fderiv ℝ V z.val (EuclideanSpace.single i 1)))) i
  rw [join_parts] at h
  rw [Matrix.diag_apply, Matrix.mul_apply_eq_vecMul]
  exact h.symm

end Curvature.AngularCutoff.Arcs
