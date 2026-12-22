import Curvature.Optical.AngularGeometry.SlabSpace
import Curvature.Optical.Buffer.Basic
import Curvature.Optical.NormalizedPhase.SliceTransport
import Curvature.Optical.RayVariation.Construction

/-!
# The buffer slab as a normalized product

The Cartesian metric coefficients of a buffer slab form a `NormalizedPhase.Product` over `[0,S]`
with lower constant `Λ⁻¹`, and `-u` is a phase on it in the sense of `NormalizedPhase.Phase`. Its
normal is `N`, its null lapse is `b` and its optical map is `-Ψ`. This gives access to the flow
and the slice transport of that phase.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere ChartPlane planeAt identifyPlane)
open AngularGeometry AngularGeometry.NormalSlab
open NormalData (Ψ Mat Family)
open Dispersive (angularD)
open Chart (Form)

/-- The coefficient matrix of a form on ℝ³. -/
def coefMatrix (F : Form Space) : Mat :=
  .of fun i k => F (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)

theorem form_coef (F : Form Space) : NormalizedPhase.form (coefMatrix F) = F := by
  ext v w
  rw [NormalizedPhase.form_apply,NormalData.bilinear_eq]
  have h (z : Space) : z = ∑ i, z i • (EuclideanSpace.single i 1 : Space) := by
    simpa using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr z).symm
  conv_rhs => rw [h v,h w]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,dotProduct,Matrix.mulVec,
    Finset.mul_sum,coefMatrix,Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- The coefficients depend linearly on the form. -/
def coefLinear : Form Space →ₗ[ℝ] Mat where
  toFun := coefMatrix
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coef_smooth : ContDiff ℝ ∞ coefMatrix :=
  (LinearMap.toContinuousLinearMap coefLinear).contDiff

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ)

include B in
theorem Λ_pos : 0 < Λ := zero_lt_one.trans_le B.one_le_Λ

/-- The slice metric in normal labels is smooth up to the caps. -/
theorem slice_smooth : Slab.Smooth (Icc 0 S) B.slab.slice := by
  rintro ⟨t,x⟩ ⟨ht,-⟩
  have h := B.slab.smooth_h (chartAt Space x) (chart_mem_maximalAtlas x) t ht x
    (mem_chart_source _ x)
  exact h.congr (.of_forall fun z => coefficients_self (B.slab.h z.1) x z.2)

theorem lapse_smooth : Slab.Smooth (Icc 0 S) B.slab.n := by
  rintro ⟨t,x⟩ ⟨ht,-⟩
  exact B.slab.smooth_n (chartAt Space x) (chart_mem_maximalAtlas x) t ht x (mem_chart_source _ x)

theorem slice_symm {t : ℝ} (ht : t ∈ Icc 0 S) (x v w : Space) :
    B.slab.slice (t,x) v w = B.slab.slice (t,x) w v := (B.slab.riemannian t ht).symm x v w

/-- The normalized product of a buffer slab. -/
def product : NormalizedPhase.Product S Λ⁻¹ (Icc 0 S) where
  time := ⟨B.pos,B.S_le⟩
  lower := inv_pos.mpr B.Λ_pos
  interval := .inl rfl
  n := B.slab.n
  g p := coefMatrix (B.slab.slice p)
  smooth_n := B.lapse_smooth
  smooth_g z hz := (B.slice_smooth z hz).postcomp hz isOpen_univ (mem_univ _) coef_smooth.contDiffOn
  lapse t ht x := ⟨(B.lapse t ht x).1,(B.lapse t ht x).2.trans one_le_two⟩
  symmetric t ht x := by
    ext i k
    exact B.slice_symm ht x _ _
  metric_lower t ht x v := by
    rw [← NormalizedPhase.form_apply,form_coef]
    exact B.lower t ht x v

@[simp] theorem product_n (p : ℝ × Space) : B.product.n p = B.slab.n p := rfl

@[simp] theorem product_h (p : ℝ × Space) : B.product.h p = B.slab.slice p := form_coef _

theorem product_length (p : ℝ × Space) : B.product.length p = B.slab.length p := by
  ext v
  rw [NormalizedPhase.Product.length,product_h]
  rfl

/-- The phase with the opposite sign. -/
def neg : Family := fun z => -B.u z

variable {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ : Sphere)

theorem neg_grad : B.product.grad B.neg p θ = -B.phase.gradU p θ := by
  have h : B.product.grad B.neg p θ =
      (B.slab.slice p).inverse (fderiv ℝ (fun x => -B.u (p.1,x,θ)) p.2) := by
    rw [NormalizedPhase.Product.grad,NormalizedPhase.Product.slope,product_h]
    rfl
  rw [h,fderiv_fun_neg,map_neg]
  refine congrArg Neg.neg ?_
  change _ = gradient 𝓘(ℝ,Space) (B.slab.h p.1) (fun x => B.u (p.1,x,θ)) p.2
  rw [gradient,mvfderiv,mfderiv_eq_fderiv]
  rfl

theorem neg_TU : B.product.TU B.neg p θ = -B.slab.rate p (B.phase.phase θ) := by
  rw [NormalizedPhase.Product.TU,NormalSlab.rate]
  change _ * derivWithin (fun s => -B.u (s,p.2,θ)) (Icc 0 S) p.1 = _
  rw [derivWithin.fun_neg,mul_neg]
  rfl

theorem length_neg (v : Space) : B.slab.length p (-v) = B.slab.length p v := by
  refine congrArg Real.sqrt ?_
  change B.slab.slice p (-v) (-v) = B.slab.slice p v v
  rw [map_neg,map_neg,neg_apply,neg_neg]

include hp in
/-- The negative of the phase satisfies `TU = -|∇U| < 0`. -/
theorem neg_eikonal : B.product.TU B.neg p θ = -B.product.length p (B.product.grad B.neg p θ) := by
  rw [neg_TU,neg_grad,product_length,length_neg]
  exact congrArg Neg.neg (B.phase.equation p hp θ (mem_univ _))

theorem neg_phase : NormalizedPhase.Phase B.product B.neg where
  smooth := by
    refine NormalData.param_iff_angles.mpr fun ξ hξ t ht x θ hθ _ => ?_
    have h := B.phase.smooth (chartAt Space x) (chart_mem_maximalAtlas x) ξ hξ t ht x
      (mem_chart_source _ x) θ ⟨hθ,mem_univ _⟩
    exact h.postcomp ⟨ht,mem_univ _⟩ isOpen_univ (mem_univ _) contDiff_neg.contDiffOn
  equation p hp θ := B.neg_eikonal hp.1 θ
  negative p hp θ := by
    rw [neg_TU]
    exact neg_neg_of_pos (B.phase.positive p hp.1 θ (mem_univ _))

include hp in
theorem neg_b : B.product.b B.neg p θ = B.b p θ := by
  rw [NormalizedPhase.Product.b,neg_grad,product_length,length_neg]
  exact congrArg Inv.inv (B.phase.equation p hp θ (mem_univ _)).symm

include hp in
theorem neg_V : B.product.V B.neg p θ = B.N p θ := by
  rw [NormalizedPhase.Product.V,B.neg_b hp,neg_grad,smul_neg]
  rfl

theorem neg_angular (t : ℝ) (x : Space) :
    angularD (fun ν => B.neg (t,x,ν)) θ = -angularD (fun ν => B.u (t,x,ν)) θ := by
  ext v
  obtain ⟨w,rfl⟩ := (identifyPlane θ).surjective v
  rw [Dispersive.angularD_apply,neg_apply,Dispersive.angularD_apply]
  exact DFunLike.congr_fun (mfderiv_neg (I := 𝓡 2) (f := fun ν => B.u (t,x,ν)) (x := θ)) w

/-- The optical map of the negative phase. -/
theorem optical_neg (t : ℝ) (x : Space) : Ψ B.neg t θ x = -Ψ B.u t θ x := by
  rw [NormalizedPhase.optical_map B.product,NormalizedPhase.optical_map B.product,
    ← WithLp.toLp_neg]
  exact congrArg (WithLp.toLp 2) (Prod.ext rfl (B.neg_angular θ t x))

end BufferSlab
end Curvature.Optical.Buffer
