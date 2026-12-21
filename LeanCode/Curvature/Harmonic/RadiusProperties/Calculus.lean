import Curvature.Harmonic.LimitNotation.Charts
import Curvature.Harmonic.LimitNotation.Scaling
import Curvature.Harmonic.Change
import Curvature.Measure.Dilation

/-!
# Rescaling harmonic coordinates and the ordered Hessian

Step 2 of `sc:harmonic:radius-properties`. In the dilated coordinates
the metric components are precomposed by the dilation. Two factors of
the scale arise from differentiating twice and the squared integral
acquires the inverse cube of that scale from the change of variables.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic

open LimitNotation
open RicciCoordinates (part flux laplace Mat)

private theorem scaled_part (s c : ℝ) (i : Fin 3) (f : X → ℝ) (y : X) :
    part i (fun x => c * f (s • x)) y = c * s * part i f (s • y) := by
  change fderiv ℝ (c • (fun x => f (s • x))) y (RicciCoordinates.axis i) = _
  rw [fderiv_const_smul_field]
  simp only [Pi.smul_apply,fderiv_comp_smul,smul_apply,smul_eq_mul,part,mul_assoc]

private theorem scaled_laplace {G H : X → Mat 3} {s : ℝ} {y : X}
    (h : H =ᶠ[𝓝 y] fun x => G (s • x)) (c : ℝ) (u : X → ℝ) :
    laplace H (fun x => c * u (s • x)) y = c * s^2 * laplace G u (s • y) := by
  have hd (a : Fin 3) : part a (fun z => ∑ b, flux H a b z *
      part b (fun x => c * u (s • x)) z) y =
      (c*s)*s * part a (fun z => ∑ b, flux G a b z * part b u z) (s • y) := by
    rw [← scaled_part]
    have he : (fun z => ∑ b, flux H a b z * part b (fun x => c * u (s • x)) z) =ᶠ[𝓝 y]
        fun z => c*s * ∑ b, flux G a b (s • z) * part b u (s • z) := by
      filter_upwards [h] with z hz
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [scaled_part]
      simp only [flux,RicciCoordinates.density,hz]
      ring
    exact DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) _
  simp only [laplace,hd,← Finset.mul_sum,RicciCoordinates.density,h.eq_of_nhds]
  ring

private theorem scaled_second (s : ℝ) (f : X → ℝ) (y : X) (a b : Fin 3) :
    Sobolev.directional [Sobolev.axis a,Sobolev.axis b] (fun x => f (s • x)) y =
      s^2 * Sobolev.directional [Sobolev.axis a,Sobolev.axis b] f (s • y) := by
  have he : part b (fun x => f (s • x)) = fun x => s * part b f (s • x) := by
    funext x
    rw [part, fderiv_comp_smul]
    rfl
  change part a (part b (fun x => f (s • x))) y = s^2 * part a (part b f) (s • y)
  rw [he,scaled_part,sq]

local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {χ : OpenPartialHomeomorph M X} {p : M}
    {s : ℝ} (hs : 0 < s) (hχ : χ ∈ maximalAtlas I ∞ M)

include hχ
private theorem matrix_germ (g : BilinearField I M) {y : X}
    (hy : y ∈ (rescaledChart χ hs).target) :
    metricMatrix (rescaledChart χ hs) ((s^2)⁻¹ • g) =ᶠ[𝓝 y]
      fun z => metricMatrix χ g (s • z) := by
  filter_upwards [(rescaledChart χ hs).open_target.mem_nhds hy] with z hz
  exact rescaled_metricMatrix hs hχ g hz


theorem laplacian_scale (hg : IsRiemannian I g) (hp : p ∈ χ.source)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ,ℝ) 2 f χ.source) (c : ℝ) :
    laplacian (rescaled_metric hg hs) (fun x => c * f x) p = c * s^2 * laplacian hg f p := by
  have hp' : p ∈ (rescaledChart χ hs).source := (rescaledChart_source hs χ).symm.subset hp
  have hf' : ContMDiffOn I 𝓘(ℝ,ℝ) 2 (fun x => c * f x) χ.source := contMDiffOn_const.mul hf
  rw [← laplace_chart (rescaled_metric hg hs) (rescaledChart_atlas hs hχ) hp'
      χ.open_source hf' hp,
    ← laplace_chart hg hχ hp χ.open_source hf hp]
  have h := scaled_laplace (matrix_germ hs hχ g ((rescaledChart χ hs).map_source hp')) c
    (f ∘ χ.symm)
  rw [rescaledChart_apply,smul_inv_smul₀ hs.ne'] at h
  exact h

theorem hessianSize_scale (g : BilinearField I M) {y : X}
    (hy : y ∈ (rescaledChart χ hs).target) :
    hessianSize (rescaledChart χ hs) ((s^2)⁻¹ • g) y = s^2 * hessianSize χ g (s • y) := by
  have he (i j a b : Fin 3) :
      Sobolev.directional [Sobolev.axis a,Sobolev.axis b]
        (fun z => metricMatrix (rescaledChart χ hs) ((s^2)⁻¹ • g) z i j) y =
      s^2 * Sobolev.directional [Sobolev.axis a,Sobolev.axis b]
        (fun z => metricMatrix χ g z i j) (s • y) := by
    have hh := (matrix_germ hs hχ g hy).fun_comp (fun G : Mat 3 => G i j)
    exact (Sobolev.directional_congr hh _).eq_of_nhds.trans
      (scaled_second s (fun z => metricMatrix χ g z i j) y a b)
  simp only [hessianSize,he,mul_pow,← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)]

omit hχ in
private theorem norm_two_dilation (f : X → ℝ) (U : Set X) (hs : 0 < s) :
    eLpNorm ((s^2) • (fun y : X => f (s • y))) 2
      (volume.restrict ((fun y : X => s • y) ⁻¹' U)) ^ 2 =
      ENNReal.ofReal s * eLpNorm f 2 (volume.restrict U) ^ 2 := by
  let V := (fun y : X => s • y) ⁻¹' U
  have hV : (fun y => (0:X) + s • y) '' V = U := by
    simp only [zero_add,V]
    exact image_preimage_eq _ (fun y => ⟨s⁻¹ • y,smul_inv_smul₀ hs.ne' y⟩)
  have h := dilation_lintegral volume (0:X) hs V (fun x => ‖f x‖ₑ^2)
  rw [hV,show Module.finrank ℝ X = 3 by simp [X]] at h
  simp only [zero_add] at h
  have hsq (F : X → ℝ) (W : Set X) :
      eLpNorm F 2 (volume.restrict W)^2 = ∫⁻ y in W, ‖F y‖ₑ^2 := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := F) (μ := volume.restrict W)
      (p := 2) two_ne_zero
  rw [eLpNorm_const_smul,Real.enorm_of_nonneg (sq_nonneg _),mul_pow,hsq,hsq,h,
    ← mul_assoc,← ENNReal.ofReal_pow (sq_nonneg _),← ENNReal.ofReal_mul (sq_nonneg _),
    show (s^2)^2 * (s^3)⁻¹ = s by field_simp]

theorem hessianNorm_scale (g : BilinearField I M) :
    hessianNorm (rescaledChart χ hs) ((s^2)⁻¹ • g) =
      ENNReal.ofReal (Real.sqrt s) * hessianNorm χ g := by
  have he : hessianSize (rescaledChart χ hs) ((s^2)⁻¹ • g)
      =ᵐ[volume.restrict (rescaledChart χ hs).target]
        (s^2) • (fun y => hessianSize χ g (s • y)) :=
    (ae_restrict_mem (rescaledChart χ hs).open_target.measurableSet).mono fun _ hy =>
      hessianSize_scale hs hχ g hy
  apply ENNReal.rpow_left_injective (by norm_num : (2:ℝ) ≠ 0)
  dsimp only
  rw [ENNReal.rpow_two,ENNReal.rpow_two,mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt hs.le,hessianNorm,hessianNorm,eLpNorm_congr_ae he,rescaledChart_target,
    norm_two_dilation _ _ hs]

end Curvature.Harmonic
