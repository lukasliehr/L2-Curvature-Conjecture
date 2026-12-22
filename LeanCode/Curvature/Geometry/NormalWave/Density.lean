import Curvature.Geometry.NormalWave.Weight
import Curvature.Geometry.NormalFoliation
import Curvature.Geometry.Bochner.Scalar
import Curvature.Geometry.Gram
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Wave operator in product coordinates

The first line of `st:geometry:wave-lemma` follows by tracing the
derivative of the weighted gradient in the product basis. The time
entry of the inverse metric supplies the minus sign.
-/

open Filter Module Set
open scoped ContDiff Topology Matrix
noncomputable section

namespace Curvature.NormalFoliation.Block
open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {n f : ℝ × E → ℝ} {h : ℝ × E → Form E}
    {g : ℝ × E → Form (ℝ × E)} {z : ℝ × E} (B : Block U n h g)
    {ι : Type*} [Fintype ι] [DecidableEq ι]

def productBasis (b : Basis ι ℝ E) : Basis (Fin 1 ⊕ ι) ℝ (ℝ × E) :=
  (Basis.singleton (Fin 1) ℝ).prod b

def J (h : ℝ × E → Form E) (b : Basis ι ℝ E) (z : ℝ × E) : ℝ :=
  Real.sqrt (gram (h z) b).det

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
theorem productBasis_time (b : Basis ι ℝ E) (i : Fin 1) :
    productBasis b (.inl i) = time E := by
  simp [productBasis,time]

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
theorem productBasis_space (b : Basis ι ℝ E) (i : ι) :
    productBasis b (.inr i) = space (b i) := by
  simp [productBasis,space]

include B

omit [FiniteDimensional ℝ E] in
theorem block_det (hz : z ∈ U) (b : Basis ι ℝ E) :
    (gram (g z) (productBasis b)).det = -(n z)^2 * (gram (h z) b).det := by
  have he : gram (g z) (productBasis b) =
      Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 => -(n z)^2) 0 0 (gram (h z) b) := by
    ext (i | i) (j | j) <;>
      simp [gram_apply,productBasis_time,productBasis_space,B.time_time hz,B.time_space hz,
        B.space_time hz,B.space_space hz]
  rw [he,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fin_one,Matrix.of_apply]

omit [FiniteDimensional ℝ E] in
theorem spatial_det_pos (hz : z ∈ U) (b : Basis ι ℝ E) :
    0 < (gram (h z) b).det :=
  gram_det_positive b (h z).toBilinForm (B.spatial_symm hz) (B.spacelike z hz)

omit [FiniteDimensional ℝ E] in
theorem density (hz : z ∈ U) (b : Basis ι ℝ E) :
    basisDensity (productBasis b) (g z) = n z * J h b z := by
  rw [basisDensity,B.block_det hz,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _),
    abs_of_pos (B.spatial_det_pos hz b),Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (B.positive _ hz).le,J]

theorem wave_gradient (hz : z ∈ U) (f : ℝ × E → ℝ) :
    scalarGradient g f z = ((-(n z)^2)⁻¹ * fderiv ℝ f z (time E),grad h f z) := by
  apply B.pair_ext hz
  · rw [B.ambient.scalarGradient_pairing _ hz,B.block z hz]
    have hn := B.positive z hz
    simp only [time,mul_one,map_zero,add_zero]
    field_simp
  intro v
  rw [B.ambient.scalarGradient_pairing _ hz,B.block z hz]
  simp [space,B.grad_lower hz]

theorem wave_trace (hf : ContDiffOn ℝ ∞ f U) (hz : z ∈ U) (b : Basis ι ℝ E) :
    scalarLaplace g f z * (n z * J h b z) =
      traceL (fderiv ℝ (fun y => (n y * J h b y) • scalarGradient g f y) z) := by
  letI := FiniteDimensional.complete ℝ E
  have hd := ((B.ambient.smooth_scalarGradient hf).contDiffAt
    (B.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have he : (g z).inverse.comp (scalarHessian g f z) =
      fderiv ℝ (scalarGradient g f) z + christoffel g z (scalarGradient g f z) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.comp_apply,add_apply,
      B.ambient.christoffel_symm hz (scalarGradient g f z) v]
    exact (B.ambient.scalarGradient_deriv hf hz v).symm
  have hY : (fun y => basisDensity (productBasis b) (g y) • scalarGradient g f y) =ᶠ[𝓝 z]
      fun y => (n y * J h b y) • scalarGradient g f y := by
    filter_upwards [B.isOpen.eventually_mem hz] with y hy
    rw [B.density hy]
  change traceL ((g z).inverse.comp (scalarHessian g f z)) * _ = _
  rw [he,← B.density hz, B.ambient.divergence_basis hz _ hd,hY.fderiv_eq]

omit B in
private theorem trace_product {Y : ℝ × E → ℝ × E} (hY : DifferentiableAt ℝ Y z)
    (b : Basis ι ℝ E) :
    traceL (fderiv ℝ Y z) = fderiv ℝ (fun y => (Y y).1) z (time E) +
      ∑ i, fderiv ℝ (fun y => dual b i (Y y).2) z (space (b i)) := by
  rw [traceL_eq_sum _ (productBasis b),Fintype.sum_sum_type,Fintype.sum_unique]
  simp only [productBasis_time,productBasis_space]
  rw [hY.hasFDerivAt.fst.fderiv]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
  · simp only [productBasis,Basis.prod_repr_inl,Basis.singleton_repr]
    rfl
  change _ = fderiv ℝ ((dual b i) ∘ fun y => (Y y).2) z (space (b i))
  rw [((dual b i).hasFDerivAt.comp z hY.hasFDerivAt.snd).fderiv]
  rfl

theorem wave_density (hf : ContDiffOn ℝ ∞ f U) (hz : z ∈ U) (b : Basis ι ℝ E) :
    scalarLaplace g f z =
      -(n z * J h b z)⁻¹ * fderiv ℝ (fun y => J h b y / n y * fderiv ℝ f y (time E)) z
        (time E) +
      (n z * J h b z)⁻¹ * ∑ i, fderiv ℝ (fun y => n y * J h b y *
        ∑ j, (gram (h y) b)⁻¹ i j * fderiv ℝ f y (space (b j))) z (space (b i)) := by
  letI := FiniteDimensional.complete ℝ E
  let Y := fun y => (n y * J h b y) • scalarGradient g f y
  have hp : n z * J h b z ≠ 0 := by
    rw [← B.density hz]
    exact (basisDensity_pos _ (B.ambient.invertible _ hz)).ne'
  have hD : ContDiffOn ℝ ∞ (fun y => n y * J h b y) U :=
    (B.ambient.basisDensity_smooth (productBasis b)).congr fun _ hy => (B.density hy b).symm
  have hY : DifferentiableAt ℝ Y z :=
    ((hD.smul (B.ambient.smooth_scalarGradient hf)).contDiffAt
      (B.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have ht : (fun y => (Y y).1) =ᶠ[𝓝 z]
      fun y => -(J h b y / n y * fderiv ℝ f y (time E)) := by
    filter_upwards [B.isOpen.eventually_mem hz] with y hy
    have hn := B.positive y hy
    simp only [Y,B.wave_gradient hy,Prod.smul_fst,smul_eq_mul]
    field_simp
  have hi (i : ι) : (fun y => dual b i (Y y).2) =ᶠ[𝓝 z]
      fun y => n y * J h b y * ∑ j, (gram (h y) b)⁻¹ i j * fderiv ℝ f y (space (b j)) := by
    filter_upwards [B.isOpen.eventually_mem hz] with y hy
    simp only [Y,B.wave_gradient hy,Prod.smul_snd,map_smul,smul_eq_mul,dual_apply,
      B.grad_coordinate hy]
  have hw := (B.wave_trace hf hz b).trans (trace_product hY b)
  rw [ht.fderiv_eq,fderiv_fun_neg,neg_apply] at hw
  simp_rw [fun i => (hi i).fderiv_eq (𝕜 := ℝ)] at hw
  rw [← inv_mul_cancel_left₀ hp (scalarLaplace g f z),
    mul_comm (n z * J h b z),hw]
  ring

end Curvature.NormalFoliation.Block
