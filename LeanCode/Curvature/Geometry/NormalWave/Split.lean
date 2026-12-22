import Curvature.Geometry.NormalFoliation
import Curvature.Geometry.Bochner.Derivative
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Wave operator in zero-shift coordinates

The second identity of `st:geometry:wave-lemma`. Contract the time and
spatial blocks separately. The normal acceleration supplies the gradient
of the log lapse, while the spatial block contributes the mean curvature.
-/

open Filter Module Set
open scoped ContDiff Topology Matrix
noncomputable section

namespace Curvature.NormalFoliation
open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (ℝ × E)} {n f : ℝ × E → ℝ} {h : ℝ × E → Form E}
    {g : ℝ × E → Form (ℝ × E)} {z : ℝ × E}

def normalDerivative (n f : ℝ × E → ℝ) (z : ℝ × E) : ℝ :=
  fderiv ℝ f z (normal n z)

theorem normalDerivative_eq (n f : ℝ × E → ℝ) (z : ℝ × E) :
    normalDerivative n f z = (n z)⁻¹ * fderiv ℝ f z (time E) := by
  rw [normalDerivative,normal,map_smul,smul_eq_mul]

namespace Block

variable [FiniteDimensional ℝ E] (B : Block U n h g)
include B

theorem hessian_normal (hf : ContDiffOn ℝ ∞ f U) (hz : z ∈ U) :
    scalarHessian g f z (normal n z) (normal n z) =
      normalDerivative n (normalDerivative n f) z -
        h z (grad h (Real.log ∘ n) z) (grad h f z) := by
  have hd := ((hf.fderiv_of_isOpen B.isOpen (m := ∞) (by simp)).contDiffAt
    (B.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hn := (B.normal_smooth.contDiffAt (B.isOpen.mem_nhds hz)).differentiableAt (by simp)
  change sliceHessian g f z (normal n z) (normal n z) = _
  rw [sliceHessian_field g hd hn (normal n),vectorDeriv,B.acceleration_log hz,
    B.spatial_symm hz,B.grad_lower hz]
  rfl

theorem hessian_spatial (hf : ContDiffOn ℝ ∞ f U) (hz : z ∈ U) (u v : E) :
    scalarHessian g f z (space u) (space v) =
      hessian h f z u v + k n g z u v * normalDerivative n f z := by
  have hd := ((hf.fderiv_of_isOpen B.isOpen (m := ∞) (by simp)).contDiffAt
    (B.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have he : fderiv ℝ (spatialD f) z (space u) v =
      fderiv ℝ (fderiv ℝ f) z (space u) (space v) := by
    let L : Lin (Lin (ℝ × E) ℝ) (Lin E ℝ) := (spaceL E).precomp ℝ
    change fderiv ℝ (L ∘ fderiv ℝ f) z (space u) v = _
    rw [(L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
    rfl
  rw [scalarHessian,oneFormD_apply,hessian_apply,he,B.gamma_space_space hz,
    map_sub,map_smul,smul_eq_mul,normalDerivative,spatialD,ContinuousLinearMap.comp_apply,
    spaceL_apply]
  ring

omit [FiniteDimensional ℝ E] in
theorem inverse_fst (hz : z ∈ U) (α : Lin (ℝ × E) ℝ) :
    ((g z).inverse α).1 = (-(n z)^2)⁻¹ * α (time E) := by
  have he := B.ambient.cometric_symm hz (ContinuousLinearMap.fst ℝ ℝ E) α
  rw [cometric,cometric,B.inverse_time hz,map_smul,smul_eq_mul] at he
  exact he

theorem inverse_snd (hz : z ∈ U) (α : Lin (ℝ × E) ℝ) :
    ((g z).inverse α).2 = (h z).inverse (α.comp (spaceL E)) := by
  apply (B.spatial_invertible hz).injective
  rw [(B.spatial_invertible hz).self_apply_inverse]
  ext v
  have he := B.block z hz ((g z).inverse α) (space v)
  rw [(B.ambient.invertible _ hz).self_apply_inverse] at he
  simpa only [ContinuousLinearMap.comp_apply,spaceL_apply,space,mul_zero,zero_add] using he.symm

theorem wave_spatial (hf : ContDiffOn ℝ ∞ f U) (hz : z ∈ U) (u : E) :
    ((g z).inverse (scalarHessian g f z (space u))).2 =
      (h z).inverse (hessian h f z u) + normalDerivative n f z • shape h (k n g) z u := by
  rw [B.inverse_snd hz,shape,ContinuousLinearMap.comp_apply,← map_smul,← map_add]
  apply congrArg (h z).inverse
  ext v
  rw [ContinuousLinearMap.comp_apply,spaceL_apply,B.hessian_spatial hf hz,
    add_apply,smul_apply,smul_eq_mul,mul_comm]

theorem wave_time (hf : ContDiffOn ℝ ∞ f U) (hz : z ∈ U) :
    ((g z).inverse (scalarHessian g f z (time E))).1 =
      -normalDerivative n (normalDerivative n f) z +
        h z (grad h (Real.log ∘ n) z) (grad h f z) := by
  rw [B.inverse_fst hz,add_comm (-normalDerivative _ _ _),← sub_eq_add_neg,← neg_sub,
    ← B.hessian_normal hf hz,normal,map_smul (scalarHessian g f z),smul_apply,
    map_smul,smul_eq_mul,smul_eq_mul,inv_neg,← inv_pow]
  ring

theorem wave_split (hf : ContDiffOn ℝ ∞ f U) (hz : z ∈ U) :
    scalarLaplace g f z = -normalDerivative n (normalDerivative n f) z +
      mean h (k n g) z * normalDerivative n f z + laplacian h f z +
        h z (grad h (Real.log ∘ n) z) (grad h f z) := by
  let b := finBasis ℝ E
  let a := (Basis.singleton (Fin 1) ℝ).prod b
  rw [scalarLaplace,metricTrace,traceL_eq_sum _ a,Fintype.sum_sum_type,Fintype.sum_unique,
    laplacian,traceL_eq_sum _ b,mean,traceL_eq_sum _ b]
  simp only [a,Basis.prod_repr_inl,Basis.prod_repr_inr,Basis.singleton_repr,
    Basis.prod_apply,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,Basis.singleton_apply,
    LinearMap.inl_apply,LinearMap.inr_apply,ContinuousLinearMap.comp_apply]
  simp only [← show time E = ((1:ℝ),(0:E)) from rfl,← show ∀ v : E, space v = ((0:ℝ),v)
    from fun _ => rfl,B.wave_time hf hz,B.wave_spatial hf hz,map_add,map_smul,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

end Block
end Curvature.NormalFoliation
