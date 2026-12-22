import Curvature.Dispersive.Rays.Operators
import Curvature.Optical.AngularGeometry.SlabOrientation
import Curvature.Optical.AngularGeometry.SphereAngles
import Curvature.Optical.AngularGeometry.PhaseAmbient
import Curvature.Optical.NormalData.Symbol
import Curvature.Optical.PhaseSlab.Norms
import Curvature.Optical.Slab.Product

/-!
# The transported exterior datum

Definition `st:fd152-3:fields`, the slab and its phases. The product `-n²dt² + g` on
`[0,S] × ℝ³` is smooth, maximal and vacuum, and `Tu_σ = -σ|∇u_σ|` with `D_x u_σ ≠ 0`. With
`v = σu_σ` and `p = D_x v` the fields `b = (pᵀg⁻¹p)^{-1/2}`, `V = bg⁻¹p` and `Π = I - V ⊗ g(V,·)`
are the null lapse, the normal and the screen projection of the increasing phase `-v`, up to the
caps.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section

namespace Curvature.Dispersive.Rays

open Angular (Space Sphere ChartPlane)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Optical.NormalData (Event Family Model Sign)
open Chart (Form Lin)

/-- A smooth maximal vacuum normal product `-n²dt² + g` on `[0,S] × ℝ³`, `0 < S ≤ 1`, with the
two signed phases `Tu_σ = -σ|∇u_σ|`, `D_x u_σ ≠ 0`. The lapse, the metric and the phases have
smooth local extensions at the caps. There are no uniform bounds. -/
structure TransportedDatum (S : ℝ) where
  pos : 0 < S
  le_one : S ≤ 1
  slab : NormalSlab (Time.Domain.closedInterval pos) Space Space
  vacuum : slab.Vacuum
  maximal : slab.Maximal
  u : Sign → Family
  smooth : ∀ σ, Slab.SmoothParam Model (Icc 0 S) (u σ)
  equation : ∀ σ, ∀ p : Event, p.1 ∈ Icc 0 S → ∀ θ, slab.rate p (fun q => u σ (q.1,q.2,θ)) =
    -σ.val * slab.length p (slab.grad p fun q => u σ (q.1,q.2,θ))
  regular : ∀ σ, ∀ p : Event, p.1 ∈ Icc 0 S → ∀ θ, fderiv ℝ (fun x => u σ (p.1,x,θ)) p.2 ≠ 0

namespace TransportedDatum

variable {S : ℝ} (D : TransportedDatum S) (σ : Sign) (p : Event) (θ : Sphere)

/-- The phase `v = σu_σ`. -/
def v : ℝ := σ.val * D.u σ (p.1,p.2,θ)

/-- The covector `p = D_x v`. -/
def momentum : Space →L[ℝ] ℝ := fderiv ℝ (fun x => D.v σ (p.1,x) θ) p.2

/-- The vector `g⁻¹p`. -/
def raised : Space := (D.slab.slice p).inverse (D.momentum σ p θ)

/-- The null lapse `b = (pᵀg⁻¹p)^{-1/2}`. -/
def b : ℝ := D.momentum σ p θ (D.raised σ p θ) ^ (-(1/2) : ℝ)

/-- The unit normal `V = bg⁻¹p`. -/
def V : Space := D.b σ p θ • D.raised σ p θ

/-- The projection `Π = I - V ⊗ g(V,·)` on spatial vectors. -/
def proj : Space →L[ℝ] Space :=
  .id ℝ Space - (D.slab.slice p (D.V σ p θ)).smulRight (D.V σ p θ)

theorem sign_sq (σ : Sign) : σ.val * σ.val = 1 := by
  rcases σ.property with h | h <;> rw [h] <;> norm_num

variable {σ p θ}

theorem slice_smooth (hp : p.1 ∈ Icc 0 S) : ContDiff ℝ ∞ (fun x => D.u σ (p.1,x,θ)) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have h := Slab.product_iff.mp (D.smooth σ) (chartAt Space x) (chart_mem_maximalAtlas x)
    (chartAt ChartPlane θ) (chart_mem_maximalAtlas θ) p.1 hp x (mem_chart_source _ x) θ
      (mem_chart_source _ θ)
  have hd := h.regular ⟨hp,mem_univ _⟩
  have hj : ContDiffWithinAt ℝ ∞ (fun y : Space => (p.1,y,chartAt ChartPlane θ θ)) univ x :=
    (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffWithinAt
  have he := contDiffWithinAt_univ.mp (hd.comp x hj fun _ _ =>
    show _ ∈ Slab.side (Icc 0 S) Model from ⟨hp,mem_univ _⟩)
  refine he.congr_of_eventuallyEq (.of_forall fun y => ?_)
  change D.u σ (p.1,y,θ) = D.u σ (p.1,y,(chartAt ChartPlane θ).symm (chartAt ChartPlane θ θ))
  rw [(chartAt ChartPlane θ).left_inv (mem_chart_source _ θ)]

theorem momentum_eq (hp : p.1 ∈ Icc 0 S) :
    D.momentum σ p θ = σ.val • fderiv ℝ (fun x => D.u σ (p.1,x,θ)) p.2 :=
  fderiv_const_mul (((D.slice_smooth hp).differentiable (by simp)) p.2) σ.val

theorem momentum_ne_zero (hp : p.1 ∈ Icc 0 S) : D.momentum σ p θ ≠ 0 := by
  rw [D.momentum_eq hp]
  refine smul_ne_zero (fun h => ?_) (D.regular σ p hp θ)
  have hs := sign_sq σ
  rw [h,mul_zero] at hs
  exact zero_ne_one hs

theorem slice_pair_raised (hp : p.1 ∈ Icc 0 S) (w : Space) :
    D.slab.slice p (D.raised σ p θ) w = D.momentum σ p θ w :=
  DFunLike.congr_fun ((slice_invertible (D := D.slab) hp).self_apply_inverse _) w

/-- The gradient of `-v` is `-g⁻¹p`. -/
theorem grad_neg (hp : p.1 ∈ Icc 0 S) :
    D.slab.grad p (fun q => -D.v σ q θ) = -D.raised σ p θ := by
  refine (slice_invertible (D := D.slab) hp).injective (ContinuousLinearMap.ext fun w => ?_)
  rw [map_neg,neg_apply,D.slice_pair_raised hp]
  refine (D.slab.grad_pair hp _ w).trans ?_
  change (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,ℝ) (fun x => -D.v σ (p.1,x) θ) p.2 : Space →L[ℝ] ℝ) w = _
  rw [mfderiv_eq_fderiv,fderiv_fun_neg]
  rfl

theorem grad_u (hp : p.1 ∈ Icc 0 S) :
    D.slab.grad p (fun q => D.u σ (q.1,q.2,θ)) = σ.val • D.raised σ p θ := by
  refine (slice_invertible (D := D.slab) hp).injective (ContinuousLinearMap.ext fun w => ?_)
  rw [map_smul,smul_apply,D.slice_pair_raised hp,D.momentum_eq hp,smul_apply,smul_smul,sign_sq,
    one_smul]
  refine (D.slab.grad_pair hp _ w).trans ?_
  change (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,ℝ) (fun x => D.u σ (p.1,x,θ)) p.2 : Space →L[ℝ] ℝ) w = _
  rw [mfderiv_eq_fderiv]
  rfl

theorem raised_pos (hp : p.1 ∈ Icc 0 S) : 0 < D.momentum σ p θ (D.raised σ p θ) := by
  rw [← D.slice_pair_raised hp]
  refine (D.slab.riemannian p.1 hp).positive p.2 _ fun h =>
    D.momentum_ne_zero hp (σ := σ) (θ := θ) ?_
  have h' : D.raised σ p θ = (0:Space) := h
  refine ContinuousLinearMap.ext fun w => ?_
  rw [← D.slice_pair_raised hp,h',map_zero]

/-- `b⁻¹ = |∇v|_g`. -/
theorem b_inv (hp : p.1 ∈ Icc 0 S) : (D.b σ p θ)⁻¹ = D.slab.length p (D.raised σ p θ) := by
  have h := D.raised_pos hp (σ := σ) (θ := θ)
  have he : D.slab.h p.1 p.2 (D.raised σ p θ) (D.raised σ p θ) =
      D.momentum σ p θ (D.raised σ p θ) := D.slice_pair_raised hp _
  rw [b,Real.rpow_neg h.le,inv_inv,← Real.sqrt_eq_rpow,NormalSlab.length,he]

theorem b_pos (hp : p.1 ∈ Icc 0 S) : 0 < D.b σ p θ := Real.rpow_pos_of_pos (D.raised_pos hp) _

theorem length_smul (c : ℝ) (w : Space) : D.slab.length p (c • w) = |c| * D.slab.length p w := by
  rw [NormalSlab.length,NormalSlab.length,← Real.sqrt_sq_eq_abs,← Real.sqrt_mul (sq_nonneg c)]
  congr 1
  change D.slab.slice p (c • w) (c • w) = c^2 * D.slab.slice p w w
  rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem sign_abs (σ : Sign) : |σ.val| = 1 := by
  rcases σ.property with h | h <;> rw [h] <;> norm_num

/-- `Tv = -b⁻¹`. -/
theorem rate_v (hp : p.1 ∈ Icc 0 S) : D.slab.rate p (fun q => D.v σ q θ) = -(D.b σ p θ)⁻¹ := by
  have h := D.equation σ p hp θ
  rw [D.grad_u hp,D.length_smul,sign_abs,one_mul,← D.b_inv hp] at h
  have he : D.slab.rate p (fun q => D.v σ q θ) =
      σ.val * D.slab.rate p (fun q => D.u σ (q.1,q.2,θ)) := by
    change _ * derivWithin (fun s => σ.val * D.u σ (s,p.2,θ)) _ p.1 = σ.val * (_ * _)
    rw [derivWithin_const_mul_field]
    ring
  rw [he,h,← mul_assoc,mul_neg,sign_sq,neg_one_mul]

theorem rate_neg (hp : p.1 ∈ Icc 0 S) :
    D.slab.rate p (fun q => -D.v σ q θ) = (D.b σ p θ)⁻¹ := by
  have h : D.slab.rate p (fun q => -D.v σ q θ) = -D.slab.rate p (fun q => D.v σ q θ) := by
    change _ * derivWithin (fun s => -D.v σ (s,p.2) θ) _ p.1 = -(_ * _)
    rw [derivWithin.fun_neg,mul_neg]
  rw [h,D.rate_v hp,neg_neg]

variable (σ) in
/-- The increasing phase `-v`, with `T(-v) = |∇v| > 0`. Its screen is the kernel of `p`. -/
def phase : SpherePhase D.slab where
  isOpen := isOpen_univ
  u := fun q => -D.v σ (q.1,q.2.1) q.2.2
  smooth := fun χ hχ ψ hψ t ht x hx θ hθ =>
    (Slab.product_iff.mp (D.smooth σ) χ hχ ψ hψ t ht x hx θ hθ.1).postcomp
      (a := fun r => -(σ.val * r)) ⟨ht,mem_univ _⟩ isOpen_univ (mem_univ _)
        (contDiff_const.mul contDiff_id).neg.contDiffOn
  equation := fun p hp θ _ => by
    rw [D.rate_neg hp,D.grad_neg hp,D.b_inv hp,← neg_one_smul ℝ,D.length_smul]
    norm_num
  positive := fun p hp θ _ => by
    rw [D.rate_neg hp]
    exact inv_pos.mpr (D.b_pos hp)

/-- The null lapse of the phase is `(pᵀg⁻¹p)^{-1/2}`. -/
theorem phase_b (hp : p.1 ∈ Icc 0 S) : (D.phase σ).b p θ = D.b σ p θ :=
  (congrArg Inv.inv (D.rate_neg hp)).trans (inv_inv _)

/-- The normal of the phase is `bg⁻¹p`. -/
theorem phase_N (hp : p.1 ∈ Icc 0 S) : (D.phase σ).N p θ = (0,D.V σ p θ) := by
  refine Prod.ext rfl ?_
  change -((D.phase σ).b p θ • D.slab.grad p (fun q => -D.v σ q θ)) = _
  rw [D.phase_b hp,D.grad_neg hp,smul_neg,neg_neg]
  rfl

/-- `V` is a unit vector. -/
theorem V_unit (hp : p.1 ∈ Icc 0 S) : D.slab.slice p (D.V σ p θ) (D.V σ p θ) = 1 := by
  have h := (PositivePhase.laws (D.phase σ) hp (mem_univ θ)).NN
  change D.slab.metric p ((D.phase σ).N p θ) ((D.phase σ).N p θ) = 1 at h
  rwa [D.phase_N hp,metric_slice,mul_zero,zero_add] at h

/-- The projection of the phase is `Π` on spatial vectors and vanishes on T. -/
theorem phase_proj (hp : p.1 ∈ Icc 0 S) (X : ℝ × Space) :
    (D.phase σ).proj p θ X = (0,D.proj σ p θ X.2) := by
  have hn := (D.slab.positive p.1 hp p.2).ne'
  have h : (D.phase σ).proj p θ X = X + D.slab.metric p X (D.slab.T p) • D.slab.T p -
      D.slab.metric p X ((D.phase σ).N p θ) • (D.phase σ).N p θ := rfl
  have h₁ : D.slab.metric p X (D.slab.T p) = -(D.slab.n p * X.1) := by
    have hs := (PositivePhase.laws (D.phase σ) hp (mem_univ θ)).symm X (D.slab.T p)
    exact hs.trans (Optical.PhaseSlab.T_pair D.slab hp X)
  have h₂ : D.slab.metric p X ((D.phase σ).N p θ) = D.slab.slice p (D.V σ p θ) X.2 := by
    rw [D.phase_N hp,metric_slice,mul_zero,zero_add]
    exact (D.slab.riemannian p.1 hp).symm p.2 _ _
  rw [h,h₁,h₂,D.phase_N hp]
  refine Prod.ext ?_ ?_
  · change X.1 + -(D.slab.n p * X.1) * (D.slab.n p)⁻¹ - _ * 0 = 0
    field_simp
    ring
  · change X.2 + -(D.slab.n p * X.1) • (0:Space) - _ = _
    rw [smul_zero,add_zero]
    rfl

/-- The screen is the kernel of `p` in the slice. -/
theorem mem_screen_iff (hp : p.1 ∈ Icc 0 S) (X : ℝ × Space) :
    X ∈ screen (D.phase σ) p θ ↔ X.1 = 0 ∧ D.momentum σ p θ X.2 = 0 := by
  have h : dx (D.phase σ) p θ = -D.momentum σ p θ := by
    change (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,ℝ) (fun x => -D.v σ (p.1,x) θ) p.2 : Space →L[ℝ] ℝ) = _
    rw [mfderiv_eq_fderiv,fderiv_fun_neg]
    rfl
  rw [mem_screen (D.phase σ) hp (mem_univ θ),h,neg_apply,neg_eq_zero]

/-- The spacetime orientation given by the standard orientation of `ℝ³`. -/
def oriented : D.slab.Oriented :=
  .ofAtlas D.slab (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (NormalFoliation.OrientedVolume.single (chart_mem_maximalAtlas (0:Space)) rfl)

end TransportedDatum
end Curvature.Dispersive.Rays
