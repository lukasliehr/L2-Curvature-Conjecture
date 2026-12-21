import Curvature.Geometry.LapseEquation.Slice

/-!
# Evolution and the maximal lapse equation

Proposition `sc:geometry:lapse`. Differentiate the lowering identity
for the shape operator before taking its trace. This gives the positive
quadratic term in the mean evolution. The vacuum conclusions require
only the Ricci value at the point. In particular the lapse equation
also applies at a cap where the time derivative of H is known to vanish.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.NormalFoliation.Block
open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {n : ℝ × E → ℝ} {h : ℝ × E → Form E}
    {g : ℝ × E → Form (ℝ × E)} {z : ℝ × E} (B : Block U n h g)
include B

theorem k_electric_entries (hz : z ∈ U) (u v : E) :
    fderiv ℝ (fun y => k n g y u v) z (time E) =
      -hessian h n z u v + n z * electric n g z u v - n z * square h (k n g) z u v := by
  rw [form_derivative ((B.k_smooth.contDiffAt (B.isOpen.mem_nhds hz)).differentiableAt (by simp)),
    B.k_electric hz]

theorem shape_square (hz : z ∈ U) (u v : E) :
    k n g z (shape h (k n g) z u) v = square h (k n g) z u v := by
  rw [square_apply,B.k_symm hz _ v,← B.shape_lower hz _ v,B.spatial_symm hz,
    B.shape_lower hz]

theorem derivative_shape_lower (hz : z ∈ U) (u v : E) :
    h z (fderiv ℝ (shape h (k n g)) z (time E) u) v =
      -hessian h n z u v + n z * electric n g z u v + n z * square h (k n g) z u v := by
  have hm := B.isOpen.mem_nhds hz
  have hd := ((B.shape_smooth.contDiffAt hm).differentiableAt (by simp)).hasFDerivAt
  have hk := ((B.k_smooth.contDiffAt hm).differentiableAt (by simp)).hasFDerivAt
  have he := hasFDerivAt_unique_on (B.isOpen.uniqueDiffOn z hz) hz
    (hasFDerivAt_eval ((B.dh hz).hasFDerivAt.clm_apply (hasFDerivAt_eval hd u)) v)
    (hasFDerivAt_eval (hasFDerivAt_eval hk u) v) (fun _ hy => B.shape_lower hy _ u v)
  have he' : h z (fderiv ℝ (shape h (k n g)) z (time E) u) v +
      fderiv ℝ h z (time E) (shape h (k n g) z u) v =
      fderiv ℝ (k n g) z (time E) u v := DFunLike.congr_fun he (time E)
  rw [B.metric_evolution hz,B.shape_square hz,B.k_electric hz] at he'
  linarith only [he']

theorem shape_evolution (hz : z ∈ U) :
    fderiv ℝ (shape h (k n g)) z (time E) =
      -((h z).inverse.comp (hessian h n z)) + n z • shape h (electric n g) z +
        n z • (shape h (k n g) z).comp (shape h (k n g) z) := by
  apply ContinuousLinearMap.ext
  intro u
  apply (B.spatial_invertible hz).injective
  apply ContinuousLinearMap.ext
  intro v
  rw [B.derivative_shape_lower hz,add_apply,add_apply,neg_apply,smul_apply,smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,map_add,map_add,map_neg,
    (B.spatial_invertible hz).self_apply_inverse,map_smul,map_smul,add_apply,add_apply,
    neg_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,B.shape_lower hz,
    B.shape_lower hz,B.shape_square hz]

theorem mean_evolution (hz : z ∈ U) :
    fderiv ℝ (mean h (k n g)) z (time E) =
      -laplacian h n z + n z * normSq h (k n g) z +
        n z * ricci g z (normal n z) (normal n z) := by
  have hd := ((B.shape_smooth.contDiffAt (B.isOpen.mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt
  have he : fderiv ℝ (mean h (k n g)) z (time E) =
      traceL (fderiv ℝ (shape h (k n g)) z (time E)) :=
    DFunLike.congr_fun ((traceL (E := E)).hasFDerivAt.comp z hd).fderiv (time E)
  rw [he,B.shape_evolution hz,map_add,map_add,map_neg,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,← B.electric_trace hz,laplacian,mean,normSq,add_right_comm]

theorem electric_vacuum (hz : z ∈ U) (hv : ricci g z = 0) (u v : E) :
    electric n g z u v = ricci (slice h z.1) z.2 u v +
      mean h (k n g) z * k n g z u v - square h (k n g) z u v := by
  rw [B.contracted_gauss hz,hv,zero_apply,zero_apply,sub_zero]

theorem adm (hz : z ∈ U) (hv : ricci g z = 0) (u v : E) :
    fderiv ℝ (k n g) z (time E) u v =
      -hessian h n z u v + n z * ricci (slice h z.1) z.2 u v +
        n z * mean h (k n g) z * k n g z u v - 2 * n z * square h (k n g) z u v := by
  rw [B.k_electric hz,B.electric_vacuum hz hv]
  ring

theorem maximal_lapse_of_deriv (hz : z ∈ U) (hv : ricci g z = 0)
    (hH : fderiv ℝ (mean h (k n g)) z (time E) = 0) :
    laplacian h n z = n z * normSq h (k n g) z := by
  rw [B.mean_evolution hz,hv,zero_apply,zero_apply,mul_zero,add_zero] at hH
  linarith only [hH]

theorem maximal_lapse (hz : z ∈ U) (hv : ricci g z = 0)
    (hH : mean h (k n g) =ᶠ[𝓝 z] 0) :
    laplacian h n z = n z * normSq h (k n g) z := by
  apply B.maximal_lapse_of_deriv hz hv
  rw [hH.fderiv_eq]
  simp

theorem maximal_lapse_on (hv : ∀ y ∈ U, ricci g y = 0)
    (hH : ∀ y ∈ U, mean h (k n g) y = 0) (hz : z ∈ U) :
    laplacian h n z = n z * normSq h (k n g) z :=
  B.maximal_lapse hz (hv _ hz) (mem_of_superset (B.isOpen.mem_nhds hz) hH)

end Curvature.NormalFoliation.Block
