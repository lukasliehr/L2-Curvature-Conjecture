import Curvature.Optical.Surface.Connection
import Mathlib.Data.Real.Sign

/-!
# The oriented surface curvature equation in local coordinates

Coordinate part of `st:x3-098:surface-connection`. The two coordinate
vectors come from any fixed ordered basis of the model space. The
density uses the positive square root, so a chart reversing the frame
orientation contributes the negative sign of the frame determinant.
-/

open Filter Module Set IsManifold Bundle VectorField
open scoped ContDiff Manifold Topology Matrix
noncomputable section

namespace Curvature.Optical.Surface.Frame

open Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : BilinearField 𝓘(ℝ,E) M} {U : Set M} (f : Frame g U)
    {p : M} {χ : OpenPartialHomeomorph M E}

local notation "I" => 𝓘(ℝ,E)

private theorem sign_density {s t : ℝ} (h : s * t = 1) :
    s = Real.sign t * √(s ^ 2) := by
  have hn : s ≠ 0 := by intro hs; simp [hs] at h
  have ht : t = s⁻¹ := by rw [← one_div,eq_div_iff hn,mul_comm,h]
  rw [ht,Real.sign_inv,Real.sqrt_sq_eq_abs]
  rcases hn.lt_or_gt with h | h
  · rw [Real.sign_of_neg h,abs_of_neg h,neg_one_mul,neg_neg]
  · rw [Real.sign_of_pos h,abs_of_pos h,one_mul]

/-- An orthonormal frame determines the sign of the metric density in
any ordered tangent basis. The frame vectors are the matrix columns. -/
theorem area_basis (hp : p ∈ U) (c : Basis (Fin 2) ℝ (TangentSpace I p)) :
    f.area p (c 0) (c 1) =
      Real.sign (c.toMatrix (fun i => f.e i p)).det *
        √(LinearMap.BilinForm.toMatrix c (g p).toBilinForm).det := by
  obtain ⟨b,hb,he⟩ := f.basis_at hp
  have h₁ : LinearMap.BilinForm.toMatrix b (g p).toBilinForm = 1 := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.one_apply]
    exact hb i j
  have hg : (LinearMap.BilinForm.toMatrix c (g p).toBilinForm).det =
      (b.toMatrix c).det ^ 2 := by
    rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c, h₁, mul_one, Matrix.det_mul,
      Matrix.det_transpose,sq]
  have hi : (b.toMatrix c).det * (c.toMatrix b).det = 1 := by
    rw [← Matrix.det_mul,Basis.toMatrix_mul_toMatrix_flip,Matrix.det_one]
  have hc : ∀ v i, g p v (f.e i p) = b.repr v i := by
    intro v i
    rw [← he]
    exact hb.coord v i
  have he' : (fun i => f.e i p) = ⇑b := (funext he).symm
  rw [he',hg,← sign_density hi,area,hc,hc,hc,hc,Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply]
  ring

/-- Frame components in a chart, with the frame index second. -/
def components (χ : OpenPartialHomeomorph M E) (b : Basis (Fin 2) ℝ E) (z : E) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  b.toMatrix (fun i => vectorCoords χ (f.e i) z)

/-- The connection form on a constant coordinate vector. -/
def ΓIn (χ : OpenPartialHomeomorph M E) (v : E) : E → ℝ :=
  f.Γ (constantField χ v) ∘ χ.symm

theorem ΓIn_smooth (hχ : χ ∈ maximalAtlas I ∞ M) (v : E) :
    ContDiffOn ℝ ∞ (f.ΓIn χ v) (χ.target ∩ χ.symm ⁻¹' U) := by
  have h := f.Γ_smooth (χ.open_source.inter f.isOpen) inter_subset_right
    ((constantField_smooth hχ v).mono inter_subset_left)
  exact contMDiffOn_iff_contDiffOn.mp (h.comp
    ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono inter_subset_left)
    (fun _ hz => ⟨χ.map_target hz.1,hz.2⟩))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem constant_differential (hχ : χ ∈ maximalAtlas I ∞ M)
    (hx : p ∈ χ.source) (u : E) :
    differential hχ hx (constantField χ u p) = u := by
  rw [← vectorCoords_apply hχ hx]
  exact constantField_coords hχ u (χ.map_source hx)

private theorem act_inChart (hχ : χ ∈ maximalAtlas I ∞ M) (hx : p ∈ χ.source)
    (hp : p ∈ U) (u v : E) :
    act (constantField χ u) (f.Γ (constantField χ v)) p =
      fderiv ℝ (f.ΓIn χ v) (χ p) u := by
  have he : f.Γ (constantField χ v) =ᶠ[𝓝 p] f.ΓIn χ v ∘ χ := by
    filter_upwards [χ.open_source.mem_nhds hx] with q hq
    simp only [ΓIn,Function.comp_apply,χ.left_inv hq]
  have hm : χ p ∈ χ.target ∩ χ.symm ⁻¹' U :=
    ⟨χ.map_source hx,show χ.symm (χ p) ∈ U by rwa [χ.left_inv hx]⟩
  have hd := ((f.ΓIn_smooth hχ v).contDiffAt
    ((χ.isOpen_inter_preimage_symm f.isOpen).mem_nhds hm)).differentiableAt (by simp)
  rw [act_coord hχ hx he hd,constant_differential hχ hx]

private theorem coordinate_bracket (hχ : χ ∈ maximalAtlas I ∞ M) (hx : p ∈ χ.source)
    (u v : E) : mlieBracket I (constantField χ u) (constantField χ v) p = 0 := by
  have hd (w) := ((constantField_smooth hχ w).contMDiffAt
    (χ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have he (w) : vectorCoords χ (constantField χ w) =ᶠ[𝓝 (χ p)] (fun _ => w) :=
    eventuallyEq_of_mem (χ.open_target.mem_nhds (χ.map_source hx)) (constantField_coords hχ w)
  apply (differential hχ hx).injective
  rw [map_zero,chart_bracket hχ hx (hd u) (hd v),(he v).fderiv_eq,(he u).fderiv_eq]
  simp

theorem area_coordinates (hχ : χ ∈ maximalAtlas I ∞ M) (hx : p ∈ χ.source)
    (hp : p ∈ U) (b : Basis (Fin 2) ℝ E) :
    f.area p (constantField χ (b 0) p) (constantField χ (b 1) p) =
      Real.sign (f.components χ b (χ p)).det *
        √(Chart.gram (coefficients χ g (χ p)) b).det := by
  let c := coordinateBasis hχ hx b
  have hc (i) : constantField χ (b i) p = c i := by
    apply (differential hχ hx).injective
    rw [constant_differential hχ hx]
    exact ((differential hχ hx).apply_symm_apply _).symm
  have hm : f.components χ b (χ p) = c.toMatrix (fun i => f.e i p) := by
    ext i j
    rw [components,Basis.toMatrix_apply,Basis.toMatrix_apply,vectorCoords_apply hχ hx]
    rfl
  have hg : Chart.gram (coefficients χ g (χ p)) b =
      LinearMap.BilinForm.toMatrix c (g p).toBilinForm := by
    ext i j
    rw [Chart.gram_apply,coefficients_apply hχ hx,LinearMap.BilinForm.toMatrix_apply]
    rfl
  rw [hc,hc,hm,hg,f.area_basis hp]

/-- The oriented curl equation in every local coordinate system. -/
theorem coordinates (hχ : χ ∈ maximalAtlas I ∞ M) (hx : p ∈ χ.source)
    (hp : p ∈ U) (b : Basis (Fin 2) ℝ E) :
    fderiv ℝ (f.ΓIn χ (b 1)) (χ p) (b 0) - fderiv ℝ (f.ΓIn χ (b 0)) (χ p) (b 1) =
      -Real.sign (f.components χ b (χ p)).det *
        √(Chart.gram (coefficients χ g (χ p)) b).det * f.K p := by
  have h := f.curvature (χ.open_source.inter f.isOpen) inter_subset_right
    (p := p) ⟨hx,hp⟩ ((constantField_smooth hχ (b 0)).mono inter_subset_left)
    ((constantField_smooth hχ (b 1)).mono inter_subset_left)
  rw [dΓ,f.act_inChart hχ hx hp,f.act_inChart hχ hx hp,f.area_coordinates hχ hx hp b] at h
  have hz : f.Γ (mlieBracket I (constantField χ (b 0)) (constantField χ (b 1))) p = 0 := by
    rw [Γ,SmoothMetric.cov,coordinate_bracket hχ hx,map_zero,map_zero,zero_apply]
  rw [hz,sub_zero] at h
  rw [h]
  ring

end Curvature.Optical.Surface.Frame
