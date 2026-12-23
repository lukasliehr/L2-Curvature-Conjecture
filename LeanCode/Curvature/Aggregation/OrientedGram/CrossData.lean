import Curvature.Aggregation.AngularProducts.Choices
import Curvature.Aggregation.PrefixHeat.Regular
import Curvature.Aggregation.SpectralSum.Gradients
import Curvature.Angular.CrossMap
import Curvature.Angular.CrossMask
import Curvature.Dispersive.Phase.Angular

/-!
# Data and notation for the signed angular form

Definition `st:fd136-3:cross-data`. A signed prefix with either increasing phase and the choices of
`p`, `j`, `Ω`, `h₀` with a finite Borel representative `h` off the annular cell zero. The
orthonormal frame of the slices is obtained from the normal coordinate vectors by the process of
Gram and Schmidt, so it does not depend on the angle. In this frame `M_X(ω)` are the components of
the normal `N_ω(X)` and `P_ω(X)` those of the spatial screen gradient `Π_ω∇f_ω(X)`. The definition
requires the two bounds of the angular differentials of `M_X` with `ε_N = 1/2400`.

On the closed slab both fields are smooth jointly with the angle, `M_X(ω)` is a unit vector
orthogonal to `P_ω(X)`, and `P_ω(X) = 0` off `E = [0,S] × supp χ₀`. At a fixed point `M_X` is a
smooth map of the sphere, and `16/15` is a two-sided chord constant.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere identifyPlane planeAt tangentIncl)
open Dispersive (angularD angularD_apply)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open SpectralSum (SmoothAmp closedSlab mem_closedSlab spaceD)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ}

namespace SignedPrefix

variable (X : SignedPrefix C S η)

/-- The components `M_X(ω)` of the normal `N_ω(X)` in the orthonormal frame of the slices. -/
def normalVec (x : Event) (θ : Sphere) : Space := X.frame.vector x (X.N x θ)

/-- The components `P_ω(X)` of the spatial screen gradient `Π_ω∇f_ω(X)` in the same frame. -/
def gradientVec (r : ℕ) (x : Event) (θ : Sphere) : Space :=
  X.frame.vector x (PhaseSlab.projN X.phase x θ (X.datum.slab.grad x fun y => X.f r y θ))

/-- The bounds `(1-ε_N)|v| ≤ |d_ωM_X[v]| ≤ (1+ε_N)|v|` with `ε_N = 1/2400` for every point of the
slab, every angle and every tangent vector. -/
def NormalDifferential : Prop := ∀ x : Event, x.1 ∈ Icc 0 S → ∀ (θ : Sphere) (v : planeAt θ),
  (1 - 1/2400) * ‖v‖ ≤ ‖angularD (X.normalVec x) θ v‖ ∧
    ‖angularD (X.normalVec x) θ v‖ ≤ (1 + 1/2400) * ‖v‖

/-- A two-sided chord constant `K_N ≥ 1`. The ratio of `|M_X(ω)-M_X(ω')|` to `|ω-ω'|` is between
`K_N⁻¹` and `K_N` at every point of the slab and for every pair of distinct angles. -/
def ChordConstant (K : ℝ) : Prop := 1 ≤ K ∧ ∀ x : Event, x.1 ∈ Icc 0 S → ∀ θ θ' : Sphere, θ ≠ θ' →
  ‖X.normalVec x θ - X.normalVec x θ'‖ / ‖(θ : Space) - θ'‖ ∈ Icc K⁻¹ K

variable {X} {x : Event} (hx : x.1 ∈ Icc 0 S)
include hx

/-- The slice metric in the components of the frame. -/
theorem frame_inner (u w : Space) :
    ⟪X.frame.vector x u,X.frame.vector x w⟫ = X.datum.slab.slice x u w := by
  have h : X.datum.slab.slice x u w =
      ∑ i, (X.frame.basis x).equivFun u i * (X.frame.basis x).equivFun w i :=
    (X.frame.ortho x hx).bilinear u w
  rw [h,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [X.frame.vector_coord hx,X.frame.vector_coord hx,real_inner_comm]
  rfl

/-- `M_X(ω)` is a unit vector. -/
theorem norm_normalVec (θ : Sphere) : ‖X.normalVec x θ‖ = 1 := by
  have h : ‖X.normalVec x θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (frame_inner hx _ _).trans (PhaseSlab.normal_unit X.phase hx (mem_univ θ))
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- `M_X(ω)·P_ω(X) = 0`. -/
theorem normal_gradient (r : ℕ) (θ : Sphere) :
    ⟪X.normalVec x θ,X.gradientVec r x θ⟫ = 0 := by
  rw [real_inner_comm]
  exact (frame_inner hx _ _).trans (PhaseSlab.projN_normal X.phase hx (mem_univ θ) _)

theorem gradientVec_apply (r : ℕ) (θ : Sphere) (i : Fin 3) : X.gradientVec r x θ i =
    spaceD (fun y => X.f r y θ) x (X.frame.basis x i) -
      spaceD (fun y => X.f r y θ) x (X.N x θ) * X.normalVec x θ i := by
  change X.datum.slab.slice x (PhaseSlab.projN X.phase x θ _) (X.frame.basis x i) = _
  rw [PhaseSlab.projN_apply,map_sub,map_smul,sub_apply,smul_apply,X.slope_pair hx]
  exact congrArg (_ - · * _) (X.slope_pair hx _ _)

/-- The length of `P_ω(X)` is the length of the projected gradient. -/
theorem norm_gradientVec (r : ℕ) (θ : Sphere) : ‖X.gradientVec r x θ‖ = X.datum.slab.length x
    (PhaseSlab.projN X.phase x θ (X.datum.slab.grad x fun y => X.f r y θ)) :=
  X.frame.vector_norm hx _

/-- `P_ω(X) = 0` off `E`, since the cutoff vanishes on a neighbourhood. -/
theorem gradientVec_off (hE : x.2 ∉ tsupport C.χ₀) (r : ℕ) (θ : Sphere) :
    X.gradientVec r x θ = 0 := by
  have h : spaceD (fun y => X.f r y θ) x = 0 := by
    have he : (fun y => X.f r (x.1,y) θ) =ᶠ[𝓝 x.2] fun _ => 0 :=
      (PrefixHeat.symbols_near X hE).mono fun y hy => (hy r x.1 hx θ).1
    exact (he.fderiv_eq).trans (fderiv_const_apply _)
  ext i
  rw [gradientVec_apply hx,h]
  simp

omit hx

/-! ### Smoothness up to both caps -/

private theorem vector_smooth {a : Event → Sphere → Space}
    (h : ∀ i, SmoothAmp S fun x θ => a x θ i) : SmoothAmp S a := by
  refine (SmoothAmp.sum (s := Finset.univ) fun i _ => (h i).smul
    (.const (EuclideanSpace.single i (1:ℝ)))).congr fun x _ θ => ?_
  ext k
  simp [Finset.sum_apply,Pi.single_apply]

variable (X)

theorem basis_smooth (i : Fin 3) : ContDiffOn ℝ ∞ (fun x => X.frame.basis x i) (closedSlab S) :=
  (X.frame_spec i).2

/-- `M` is smooth jointly with the angle. -/
theorem normalVec_smooth : SmoothAmp S X.normalVec :=
  vector_smooth fun i => X.conormal_smooth.apply (.of_space (X.basis_smooth i))

/-- `P` is smooth jointly with the angle. -/
theorem gradientVec_smooth (r : ℕ) : SmoothAmp S (X.gradientVec r) := vector_smooth fun i => by
  have h := (X.f_smooth r).spaceD X.datum.pos
  refine ((h.apply (.of_space (X.basis_smooth i))).add ((h.apply X.normal_smooth).mul
    (X.normalVec_smooth.post (φ := fun u : Space => u i) (by fun_prop))).neg).congr
      fun x hx θ => ?_
  rw [gradientVec_apply hx,sub_eq_add_neg]

/-! ### The map of the sphere at a fixed point -/

/-- `M_X` as a map of the unit sphere. -/
def normalMap {x : Event} (hx : x.1 ∈ Icc 0 S) (θ : Sphere) : Sphere :=
  ⟨X.normalVec x θ,mem_sphere_zero_iff_norm.mpr (norm_normalVec hx θ)⟩

theorem normalVec_angle (hx : x.1 ∈ Icc 0 S) :
    ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ (X.normalVec x) := by
  have h : ContMDiffOn (𝓘(ℝ,ℝ × Space).prod (𝓡 2)) 𝓘(ℝ,Space) ∞
      (fun z : (ℝ × Space) × Sphere => X.normalVec z.1 z.2) (closedSlab S ×ˢ univ) :=
    X.normalVec_smooth
  exact h.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
    fun θ => ⟨mem_closedSlab.mpr hx,mem_univ θ⟩

theorem normalMap_smooth (hx : x.1 ∈ Icc 0 S) : ContMDiff (𝓡 2) (𝓡 2) ∞ (X.normalMap hx) :=
  (X.normalVec_angle hx).codRestrict_sphere _

/-- The differential of `M_X` as a map of the sphere. -/
theorem normalMap_differential (hx : x.1 ∈ Icc 0 S) (θ : Sphere) (v : TangentSpace (𝓡 2) θ) :
    tangentIncl (X.normalMap hx θ) (mfderiv (𝓡 2) (𝓡 2) (X.normalMap hx) θ v) =
      angularD (X.normalVec x) θ (identifyPlane θ v) := by
  have h₁ : MDifferentiableAt (𝓡 2) (𝓡 2) (X.normalMap hx) θ :=
    (X.normalMap_smooth hx).mdifferentiable (by simp) θ
  have h₂ : MDifferentiableAt (𝓡 2) 𝓘(ℝ,Space) (Subtype.val : Sphere → Space) (X.normalMap hx θ) :=
    contMDiff_coe_sphere.mdifferentiable (n := ∞) (by simp) _
  rw [angularD_apply]
  exact (congrArg (fun L => L v) (mfderiv_comp θ h₂ h₁)).symm

theorem norm_identifyPlane (θ : Sphere) (v : TangentSpace (𝓡 2) θ) :
    ‖identifyPlane θ v‖ = ‖tangentIncl θ v‖ := rfl

variable {X} (h : X.NormalDifferential)
include h

/-- The hypotheses of the sphere-map lemma for `M_X` with `ε = 1/2400`. -/
theorem NormalDifferential.map_bounds (hx : x.1 ∈ Icc 0 S) (θ : Sphere)
    (v : TangentSpace (𝓡 2) θ) :
    (1 - 1/2400) * ‖tangentIncl θ v‖ ≤
        ‖tangentIncl (X.normalMap hx θ) (mfderiv (𝓡 2) (𝓡 2) (X.normalMap hx) θ v)‖ ∧
      ‖tangentIncl (X.normalMap hx θ) (mfderiv (𝓡 2) (𝓡 2) (X.normalMap hx) θ v)‖ ≤
        (1 + 1/2400) * ‖tangentIncl θ v‖ := by
  rw [X.normalMap_differential hx θ v,← norm_identifyPlane]
  exact h x hx θ (identifyPlane θ v)

/-- One may take `K_N = 16/15`. -/
theorem NormalDifferential.chord : X.ChordConstant (16/15) := by
  refine ⟨by norm_num,fun x hx θ θ' hθ => ?_⟩
  have h₁ := (Angular.cross_map_substitution (X.normalMap_smooth hx) (by norm_num) le_rfl
    (h.map_bounds hx)).1 θ θ' hθ
  exact h₁

end SignedPrefix

/-- `c_m = (r_* - 2c_*)/K_N`. -/
def CapConstants.chordLower (k : CapConstants) (K : ℝ) : ℝ := (k.r - 2 * k.c) / K

/-- `C₁ = K_N(r_* + 2c_*)`. -/
def CapConstants.chordUpper (k : CapConstants) (K : ℝ) : ℝ := K * (k.r + 2 * k.c)

/-- **Definition** `st:fd136-3:cross-data`. A signed prefix with either increasing phase, any
choices of `p`, `j`, `Ω`, `h₀` with a finite Borel representative `h` which is zero off the annular
cell, and the bounds of the angular differentials of the normals. -/
structure CrossData (C : PrefixChoices p) where
  S : ℝ
  η : ℝ
  X : SignedPrefix C S η
  choice : SpectralChoice X
  differential : X.NormalDifferential

namespace CrossData

variable (d : CrossData C)

/-- The scale `Λ = 2^j`. -/
def Λ : ℝ := (2:ℝ) ^ d.choice.j

/-- `e = ηκ^p` with `κ = 1/64`. -/
def e : ℝ := d.X.e d.choice.r

/-- `E = [0,S] × supp χ₀`. -/
def E : Set Event := Icc 0 d.S ×ˢ tsupport C.χ₀

/-- `B = [Λ/2,2Λ]`. -/
def B : Set ℝ := Icc (d.Λ / 2) (2 * d.Λ)

/-- `ρ = Λ^(-1/2)`. -/
def ρ : ℝ := d.Λ ^ (-(1:ℝ)/2)

/-- `M_X(ω)`, the components of the normal. -/
def M (x : Event) (θ : Sphere) : Space := d.X.normalVec x θ

/-- `P_ω(X)`, the components of the spatial screen gradient. -/
def P (x : Event) (θ : Sphere) : Space := d.X.gradientVec d.choice.r x θ

theorem Λ_pos : 0 < d.Λ := pow_pos two_pos _

theorem one_le_Λ : 1 ≤ d.Λ := one_le_pow₀ one_le_two

theorem ρ_pos : 0 < d.ρ := Real.rpow_pos_of_pos d.Λ_pos _

/-- Off E the field `P_ω` is zero, at every point of the slab. -/
theorem P_off {x : Event} (hx : x.1 ∈ Icc 0 d.S) (hE : x ∉ d.E) (θ : Sphere) : d.P x θ = 0 :=
  SignedPrefix.gradientVec_off hx (fun h => hE ⟨hx,h⟩) _ θ

/-- The number `16/15` is a two-sided chord constant for every such datum. -/
theorem chord : d.X.ChordConstant (16/15) := d.differential.chord

end CrossData

end Curvature.Aggregation
