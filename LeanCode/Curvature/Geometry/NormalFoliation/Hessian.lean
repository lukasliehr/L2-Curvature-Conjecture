import Curvature.Geometry.NormalFoliation.Coordinates

/-!
# Scalar Hessians on a spatial slice

In `st:geometry:normal-foliation`, differentiating a vector field
inside the first term of the Hessian produces exactly the ordinary
derivative subtracted by the connection term. The slice formula needs
only spatial derivatives. Jointly smooth representatives in a normal
chart give the same Hessian by restriction to the slice.
-/

open Filter Module Set
open scoped ContDiff Topology Matrix
noncomputable section

namespace Curvature.NormalFoliation
open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The spatial operator also applies when no time derivative is given. -/
def sliceHessian (H : E → Form E) (f : E → ℝ) (x : E) : Form E :=
  fderiv ℝ (fderiv ℝ f) x -
    (ContinuousLinearMap.compL ℝ E E ℝ (fderiv ℝ f x)).comp (christoffel H x)

theorem sliceHessian_apply (H : E → Form E) (f : E → ℝ) (x u v : E) :
    sliceHessian H f x u v =
      fderiv ℝ (fderiv ℝ f) x u v - fderiv ℝ f x (christoffel H x u v) := rfl

theorem sliceHessian_field (H : E → Form E) {f : E → ℝ} {Y : E → E} {x : E}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (hY : DifferentiableAt ℝ Y x) (X : E → E) :
    sliceHessian H f x (X x) (Y x) =
      fderiv ℝ (fun y => fderiv ℝ f y (Y y)) x (X x) -
        fderiv ℝ f x (vectorDeriv (christoffel H) X Y x) := by
  rw [sliceHessian_apply, (hf.hasFDerivAt.clm_apply hY.hasFDerivAt).fderiv,
    add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,vectorDeriv,map_add]
  ring

theorem sliceHessian_coordinates {ι : Type*} [Fintype ι] (H : E → Form E)
    {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ (fderiv ℝ f) x)
    (b : Basis ι ℝ E) (i j : ι) :
    sliceHessian H f x (b i) (b j) =
      fderiv ℝ (fun y => fderiv ℝ f y (b j)) x (b i) -
        ∑ a, b.repr (christoffel H x (b i) (b j)) a * fderiv ℝ f x (b a) := by
  rw [sliceHessian_apply,(hasFDerivAt_eval hf.hasFDerivAt (b j)).fderiv,
    ContinuousLinearMap.flip_apply]
  conv_lhs => rhs; rw [← b.sum_repr (christoffel H x (b i) (b j)), map_sum]
  simp only [map_smul,smul_eq_mul]

variable {U : Set (ℝ × E)} {n f : ℝ × E → ℝ} {h : ℝ × E → Form E}
    {g : ℝ × E → Form (ℝ × E)} {z : ℝ × E}

theorem spatialD_smooth (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (spatialD f) U :=
  (hf.fderiv_of_isOpen ho (by simp)).clm_comp contDiffOn_const

theorem hessian_eq_slice (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hz : z ∈ U) :
    hessian h f z = sliceHessian (slice h z.1) (slice f z.1) z.2 := by
  have he : fderiv ℝ (slice f z.1) =ᶠ[𝓝 z.2] slice (spatialD f) z.1 := by
    have hu : IsOpen (sliceDomain U z.1) := ho.preimage (continuous_const.prodMk continuous_id)
    filter_upwards [hu.mem_nhds (show z.2 ∈ sliceDomain U z.1 from hz)] with y hy
    exact slice_derivative (z := (z.1,y))
      ((hf.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))
  have hd := ((spatialD_smooth ho hf).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  rw [hessian,sliceHessian,he.fderiv_eq,slice_derivative hd,he.eq_of_nhds]
  rfl

namespace Block
variable [FiniteDimensional ℝ E] (B : Block U n h g)
include B

theorem grad_smooth (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (grad h f) U :=
  B.inverse_smooth.clm_apply (spatialD_smooth B.isOpen hf)

/-- Lowering the covariant derivative of the slice gradient gives
the Hessian. This identity is in the original product coordinates. -/
theorem derivative_grad (hf : ContDiffOn ℝ ∞ f U) (hz : z ∈ U) (u v : E) :
    h z (fderiv ℝ (grad h f) z (space u) + sliceGamma h z u (grad h f z)) v =
      hessian h f z u v := by
  have he : (fun y => h y (grad h f y)) =ᶠ[𝓝 z] spatialD f := by
    filter_upwards [B.isOpen.mem_nhds hz] with y hy
    exact (B.spatial_invertible hy).self_apply_inverse _
  have hd := ((B.grad_smooth hf).contDiffAt (B.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hc := (B.slice_metric z.1).compatible (x := z.2) hz u (grad h f z) v
  rw [slice_derivative (B.dh hz)] at hc
  change fderiv ℝ h z (space u) (grad h f z) v =
    h z (sliceGamma h z u (grad h f z)) v + h z (grad h f z) (sliceGamma h z u v) at hc
  rw [hessian_apply,← he.fderiv_eq,((B.dh hz).hasFDerivAt.clm_apply hd.hasFDerivAt).fderiv,
    add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    add_apply,hc,he.eq_of_nhds,map_add,add_apply]
  ring

theorem grad_derivative (hz : z ∈ U) (u v : E) :
    h z (fderiv ℝ (grad h n) z (space u) + sliceGamma h z u (grad h n z)) v =
      hessian h n z u v :=
  B.derivative_grad B.lapse hz u v

theorem laplacian_coordinates (hz : z ∈ U) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E) (f : ℝ × E → ℝ) :
    laplacian h f z = ∑ i, ∑ j, (gram (h z) b)⁻¹ i j * hessian h f z (b i) (b j) :=
  B.mean_coordinates hz b (hessian h f)

end Block
end Curvature.NormalFoliation
