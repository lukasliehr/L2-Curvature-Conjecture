import Curvature.Hypersurface.Basic

/-!
# Splitting the actual ambient derivative in an adapted chart

The signed normal coefficient is recovered from the metric derivative
of the orthogonality identity. The tangential coefficient is identified
by the Koszul formula of the induced metric.
-/

open Filter Module Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Hypersurface.Slice

open Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Slice E F) {x : E}

theorem normal_right (hx : x ∈ s.U) (u : E) : s.g (s.L x) (s.L u) (s.N x) = 0 :=
  (s.ambient.symm _ (s.maps hx) _ _).trans (s.normal x hx u)

/-- Compatibility of the pullback connection with the ambient pairing. -/
theorem derivative_pair (hx : x ∈ s.U) {Y Z : E → F}
    (hy : DifferentiableAt ℝ Y x) (hz : DifferentiableAt ℝ Z x) (u : E) :
    fderiv ℝ (fun y => s.g (s.L y) (Y y) (Z y)) x u =
      s.g (s.L x) (s.along Y x u) (Z x) + s.g (s.L x) (Y x) (s.along Z x u) := by
  have hc := (s.ambient.smooth.contDiffAt
    (s.ambient.isOpen.mem_nhds (s.maps hx))).differentiableAt (by simp)
  have hg := hc.hasFDerivAt.comp x s.L.hasFDerivAt
  have h := (hg.clm_apply hy.hasFDerivAt).clm_apply hz.hasFDerivAt
  simp only [Function.comp_def] at h
  rw [h.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, s.ambient.compatible (s.maps hx), along, map_add]
  ring

theorem normalD_orthogonal (hx : x ∈ s.U) (u : E) :
    s.g (s.L x) (s.normalD x u) (s.N x) = 0 := by
  have hn := (s.smooth.contDiffAt (s.metric.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have h := s.derivative_pair hx hn hn u
  have he : (fun y => s.g (s.L y) (s.N y) (s.N y)) =ᶠ[𝓝 x] fun _ => s.ε :=
    (s.metric.isOpen.eventually_mem hx).mono s.unit
  rw [he.fderiv_eq (𝕜 := ℝ), fderiv_const_apply, zero_apply,
    s.ambient.symm _ (s.maps hx) (s.N x)] at h
  rw [normalD_apply]
  linarith only [h]

theorem normalD_pair (hx : x ∈ s.U) (u v : E) :
    s.g (s.L x) (s.normalD x u) (s.L v) =
      -s.g (s.L x) (christoffel s.g (s.L x) (s.L u) (s.L v)) (s.N x) := by
  have hn := (s.smooth.contDiffAt (s.metric.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have h := s.derivative_pair hx hn (differentiableAt_const (s.L v)) u
  have he : (fun y => s.g (s.L y) (s.N y) (s.L v)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    (s.metric.isOpen.eventually_mem hx).mono fun y hy => s.normal y hy v
  rw [he.fderiv_eq (𝕜 := ℝ), fderiv_const_apply, zero_apply] at h
  simp only [along, fderiv_const_apply, zero_apply, zero_add] at h
  rw [normalD_apply, along, s.ambient.symm _ (s.maps hx) _ (s.N x)]
  linarith only [h]

theorem b_symm (hx : x ∈ s.U) (u v : E) : s.b x u v = s.b x v u := by
  rw [b_apply, b_apply, s.normalD_pair hx, s.normalD_pair hx,
    s.ambient.christoffel_symm (s.maps hx) (s.L v)]

theorem induced_derivative (hx : x ∈ s.U) (u v w : E) :
    fderiv ℝ s.h x u v w =
      s.g (s.L x) (christoffel s.g (s.L x) (s.L u) (s.L v)) (s.L w) +
      s.g (s.L x) (christoffel s.g (s.L x) (s.L u) (s.L w)) (s.L v) := by
  have he : (fun y => s.h y v w) =ᶠ[𝓝 x] fun y => s.g (s.L y) (s.L v) (s.L w) :=
    (s.metric.isOpen.eventually_mem hx).mono fun y hy => s.induced y hy v w
  have hd := (s.metric.smooth.contDiffAt (s.metric.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have h₁ := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  have h₂ := s.derivative_pair hx (differentiableAt_const (s.L v)) (differentiableAt_const (s.L w)) u
  rw [← he.fderiv_eq (𝕜 := ℝ), h₁.fderiv] at h₂
  rw [s.ambient.symm _ (s.maps hx) _ (s.L v)]
  simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add, along, fderiv_const_apply] using h₂

theorem tangential_christoffel (hx : x ∈ s.U) (u v w : E) :
    s.g (s.L x) (christoffel s.g (s.L x) (s.L u) (s.L v)) (s.L w) =
      s.h x (christoffel s.h x u v) w := by
  rw [s.metric.christoffel_lower hx, s.induced_derivative hx, s.induced_derivative hx,
    s.induced_derivative hx, s.ambient.christoffel_symm (s.maps hx) (s.L v) (s.L u),
    s.ambient.christoffel_symm (s.maps hx) (s.L w) (s.L u),
    s.ambient.christoffel_symm (s.maps hx) (s.L w) (s.L v)]
  ring

variable [FiniteDimensional ℝ F]

/-- The kernel of the normal covector is exactly the image of the inclusion. -/
theorem tangent_range (hx : x ∈ s.U) :
    s.L.range = (s.g (s.L x) (s.N x)).ker := by
  let c := (s.g (s.L x) (s.N x)).toLinearMap
  have hc : Function.Surjective c := by
    intro a
    refine ⟨(a * s.ε) • s.N x, ?_⟩
    change s.g (s.L x) (s.N x) _ = _
    rw [map_smul, smul_eq_mul, s.unit x hx, mul_assoc, s.sign, mul_one]
  have hr := c.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hc, finrank_top, Module.finrank_self, s.codim] at hr
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨u, rfl⟩
    exact s.normal x hx u
  · rw [LinearMap.finrank_range_of_inj s.injective]
    change finrank ℝ c.ker ≤ _
    omega

theorem project_mem (hx : x ∈ s.U) (W : F) : s.project x W ∈ s.L.range := by
  rw [s.tangent_range hx, LinearMap.mem_ker]
  change s.g (s.L x) (s.N x) (s.project x W) = 0
  rw [project, coefficient, map_sub, map_smul, smul_eq_mul, s.unit x hx,
    s.ambient.symm _ (s.maps hx) W, mul_comm s.ε, mul_assoc, s.sign, mul_one, sub_self]

omit [FiniteDimensional ℝ F] in
theorem project_tangent (hx : x ∈ s.U) (u : E) : s.project x (s.L u) = s.L u := by
  simp [project, coefficient, s.normal_right hx]

omit [FiniteDimensional ℝ F] in
theorem project_normal (hx : x ∈ s.U) : s.project x (s.N x) = 0 := by
  simp [project, coefficient, s.unit x hx, s.sign]

theorem ext_by_pairing (hx : x ∈ s.U) {v w : F}
    (hn : s.g (s.L x) v (s.N x) = s.g (s.L x) w (s.N x))
    (ht : ∀ z, s.g (s.L x) v (s.L z) = s.g (s.L x) w (s.L z)) : v = w := by
  apply (s.ambient.invertible _ (s.maps hx)).injective
  apply ContinuousLinearMap.ext
  intro W
  obtain ⟨z, hz⟩ := s.project_mem hx W
  have he := ht z
  rw [show s.L z = s.project x W from hz, project, map_sub, map_sub, map_smul, map_smul, hn] at he
  linarith only [he]

/-- Decomposition of the connection on constant coordinate fields. -/
theorem split_christoffel (hx : x ∈ s.U) (u v : E) :
    christoffel s.g (s.L x) (s.L u) (s.L v) =
      s.L (christoffel s.h x u v) - s.b x u v • s.N x := by
  apply s.ext_by_pairing hx
  · rw [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, s.unit x hx,
      s.normal_right hx, b_apply, s.normalD_pair hx]
    linear_combination -(s.g (s.L x) (christoffel s.g (s.L x) (s.L u) (s.L v)) (s.N x)) * s.sign
  · intro w
    rw [map_sub, sub_apply, map_smul, smul_apply, s.normal x hx, smul_zero, sub_zero,
      s.tangential_christoffel hx, s.induced x hx]

theorem split_normal (hx : x ∈ s.U) (u : E) :
    s.normalD x u = s.ε • s.L (s.shape x u) := by
  apply s.ext_by_pairing hx
  · rw [s.normalD_orthogonal hx, map_smul, smul_apply, s.normal_right hx, smul_zero]
  · intro w
    rw [map_smul, smul_apply, smul_eq_mul, ← s.induced x hx, s.shape_lower hx, b_apply,
      ← mul_assoc, s.sign, one_mul]

theorem split_tangent (hx : x ∈ s.U) {Y : E → E} (hY : DifferentiableAt ℝ Y x) (u : E) :
    s.along (s.L ∘ Y) x u =
      s.L (fderiv ℝ Y x u + christoffel s.h x u (Y x)) - s.b x u (Y x) • s.N x := by
  rw [along, fderiv_comp x s.L.differentiableAt hY, s.L.fderiv, ContinuousLinearMap.comp_apply,
    Function.comp_apply, s.split_christoffel hx, map_add, add_sub_assoc]

end Curvature.Hypersurface.Slice
