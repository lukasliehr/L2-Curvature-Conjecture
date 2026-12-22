import Curvature.Geometry.LapseEquation.Evolution
import Curvature.Geometry.VolumeEvolution.Density
import Curvature.Geometry.NormalFoliation.Norm
import Curvature.Measure.ChartDensity.Euclidean
import Curvature.Measure.Divergence.Weight

/-!
# The maximal lapse equation differentiated in time

Coordinate form of `st:fd154-1:normal-equation`. The coefficients are smooth on an open set and
the vacuum and maximality equations hold on a subset S with unique differentials, so that S may
be the part of a closed slab in a chart. A smooth function that is zero on S has zero
differential there, and the equations can be differentiated once in time also on the faces.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.NormalFoliation
open Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {U S : Set (ℝ × E)} {n f : ℝ × E → ℝ}
    {h : ℝ × E → Form E} {g : ℝ × E → Form (ℝ × E)} {z : ℝ × E}

/-- The derivative in time at fixed spatial coordinates. -/
def rate (f : ℝ × E → ℝ) (z : ℝ × E) : ℝ := fderiv ℝ f z (time E)

/-- The spatial divergence `ρ⁻¹ Dᵢ(ρ Yⁱ)` for the density of a fixed basis. -/
def spatialDivergence (b : Basis ι ℝ E) (h : ℝ × E → Form E) (Y : ℝ × E → E) (z : ℝ × E) : ℝ :=
  (density b h z)⁻¹ * traceL ((fderiv ℝ (fun y => density b h y • Y y) z).comp (spaceL E))

/-- The vector `2n k♯(dn)` of the differentiated lapse equation. -/
def flux (n : ℝ × E → ℝ) (h K : ℝ × E → Form E) (z : ℝ × E) : E :=
  (2 * n z) • shape h K z (grad h n z)

/-- The form `-∇²n + n Ric(h)` on a slice. -/
def accel (h : ℝ × E → Form E) (n : ℝ × E → ℝ) (z : ℝ × E) : Form E :=
  -hessian h n z + n z • ricci (slice h z.1) z.2

/-- A smooth function that is zero on a set with unique differentials has zero differential. -/
theorem fderiv_zero_on {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set V} {z : V} {u : V → F}
    (hs : UniqueDiffWithinAt ℝ S z) (hz : z ∈ S) (hu : DifferentiableAt ℝ u z)
    (h₀ : ∀ y ∈ S, u y = 0) : fderiv ℝ u z = 0 := by
  rw [← hu.fderivWithin hs,fderivWithin_congr h₀ (h₀ z hz)]
  exact fderivWithin_const_apply (c := (0:F))

omit [FiniteDimensional ℝ E] in
/-- Second derivatives commute. -/
theorem second_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℝ × E → F}
    (ho : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) (hz : z ∈ U) (v w : ℝ × E) :
    fderiv ℝ (fun y => fderiv ℝ u y v) z w = fderiv ℝ (fun y => fderiv ℝ u y w) z v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    ((hu.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).contDiffAt (ho.mem_nhds hz)).differentiableAt
      (by simp)
  have hs := (hu.contDiffAt (ho.mem_nhds hz)).isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  rw [(hasFDerivAt_eval hd.hasFDerivAt v).fderiv,(hasFDerivAt_eval hd.hasFDerivAt w).fderiv]
  exact hs w v

namespace Block
variable (B : Block U n h g)
include B

omit [FiniteDimensional ℝ E] in
theorem density_eq_metric (hz : z ∈ U) (b : OrthonormalBasis ι ℝ E) :
    metricDensity b (h z) = density b.toBasis h z :=
  metricDensity_of_positive b (B.spatial_symm hz) (B.spacelike z hz)

theorem divergence_eq (hz : z ∈ U) (b : OrthonormalBasis ι ℝ E) {Y : ℝ × E → E}
    (hY : DifferentiableAt ℝ Y z) :
    spatialDivergence b.toBasis h Y z =
      traceL ((fderiv ℝ Y z).comp (spaceL E) + sliceGamma h z (Y z)) := by
  have hp := B.density_pos hz b.toBasis
  have hd := ((B.density_smooth b.toBasis).contDiffAt (B.isOpen.mem_nhds hz)).differentiableAt
    (by simp)
  have hm := B.slice_metric z.1
  have hY' : DifferentiableAt ℝ (slice Y z.1) z.2 :=
    hY.comp z.2 ((differentiableAt_const _).prodMk differentiableAt_id)
  have he := hm.divergence_density (x := z.2) hz b hY'
  have hn : (fun y => metricDensity b (slice h z.1 y) • slice Y z.1 y) =ᶠ[𝓝 z.2]
      slice (fun y => density b.toBasis h y • Y y) z.1 := by
    filter_upwards [hm.isOpen.mem_nhds hz] with y hy
    exact congrArg (· • Y (z.1,y)) (B.density_eq_metric (z := (z.1,y)) hy b)
  rw [hn.fderiv_eq,slice_derivative (f := fun y => density b.toBasis h y • Y y)
    (hd.smul hY),slice_derivative hY] at he
  change _ * metricDensity b (h z) = _ at he
  rw [B.density_eq_metric hz b] at he
  rw [spatialDivergence,← he,mul_comm _ (density b.toBasis h z),inv_mul_cancel_left₀ hp.ne']
  rfl

/-- The Laplacian of a slice in divergence form. -/
theorem laplacian_divergence (hf : ContDiffOn ℝ ∞ f U) (hz : z ∈ U) (b : OrthonormalBasis ι ℝ E) :
    laplacian h f z = spatialDivergence b.toBasis h (grad h f) z := by
  have hd := ((B.grad_smooth hf).contDiffAt (B.isOpen.mem_nhds hz)).differentiableAt (by simp)
  rw [B.divergence_eq hz b hd,laplacian]
  apply congrArg traceL
  apply ContinuousLinearMap.ext
  intro u
  apply (B.spatial_invertible hz).injective
  rw [ContinuousLinearMap.comp_apply,(B.spatial_invertible hz).self_apply_inverse]
  apply ContinuousLinearMap.ext
  intro v
  have hs := (B.slice_metric z.1).christoffel_symm (x := z.2) hz (grad h f z) u
  change _ = h z (_ + sliceGamma h z (grad h f z) u) v
  rw [show sliceGamma h z (grad h f z) u = sliceGamma h z u (grad h f z) from hs]
  exact (B.derivative_grad hf hz u v).symm

omit [FiniteDimensional ℝ E] in
theorem rate_smooth (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (rate f) U :=
  (hf.fderiv_of_isOpen B.isOpen (by simp)).clm_apply contDiffOn_const

omit [FiniteDimensional ℝ E] in
theorem differentiable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℝ × E → F}
    (hz : z ∈ U) (hu : ContDiffOn ℝ ∞ u U) : DifferentiableAt ℝ u z :=
  (hu.contDiffAt (B.isOpen.mem_nhds hz)).differentiableAt (by simp)

/-- The time derivative of the slice gradient of a function. -/
theorem gradient_evolution (hf : ContDiffOn ℝ ∞ f U) (hz : z ∈ U) :
    fderiv ℝ (grad h f) z (time E) =
      grad h (rate f) z + (2 * n z) • shape h (k n g) z (grad h f z) := by
  have hm := B.isOpen.mem_nhds hz
  have hd := (((B.grad_smooth hf).contDiffAt hm).differentiableAt (by simp)).hasFDerivAt
  apply (B.spatial_invertible hz).injective
  apply ContinuousLinearMap.ext
  intro v
  have hr : DifferentiableAt ℝ (fun y => fderiv ℝ f y (space v)) z :=
    (((hf.fderiv_of_isOpen B.isOpen (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
      contDiffOn_const).contDiffAt hm).differentiableAt (by simp)
  have he := hasFDerivAt_unique_on (B.isOpen.uniqueDiffOn z hz) hz
    (hasFDerivAt_eval ((B.dh hz).hasFDerivAt.clm_apply hd) v) hr.hasFDerivAt
    (fun _ hy => B.grad_lower hy f v)
  have he' : h z (fderiv ℝ (grad h f) z (time E)) v +
      fderiv ℝ h z (time E) (grad h f z) v =
      fderiv ℝ (fun y => fderiv ℝ f y (space v)) z (time E) := DFunLike.congr_fun he (time E)
  rw [B.metric_evolution hz,second_symm B.isOpen hf hz] at he'
  rw [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,B.shape_lower hz,B.grad_lower hz]
  change _ = fderiv ℝ (fun y => fderiv ℝ f y (time E)) z (space v) + _
  linarith only [he']

/-- In a vacuum block with zero mean curvature at a point, the raised second form has
derivative `h⁻¹(-∇²n + n Ric)`. -/
theorem shape_maximal (hz : z ∈ U) (hv : ricci g z = 0) (hH : mean h (k n g) z = 0) :
    fderiv ℝ (shape h (k n g)) z (time E) = (h z).inverse.comp (accel h n z) := by
  rw [B.shape_evolution hz]
  apply ContinuousLinearMap.ext
  intro u
  apply (B.spatial_invertible hz).injective
  apply ContinuousLinearMap.ext
  intro v
  have hi := (B.spatial_invertible hz).self_apply_inverse
  rw [add_apply,add_apply,neg_apply,smul_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,map_add,map_add,map_neg,
    hi,hi,map_smul,map_smul,add_apply,add_apply,neg_apply,smul_apply,smul_apply,
    B.shape_lower hz,B.shape_lower hz,B.shape_square hz,B.electric_vacuum hz hv,hH,accel,
    add_apply,add_apply,neg_apply,neg_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    smul_eq_mul]
  ring

theorem normSq_maximal (hz : z ∈ U) (hv : ricci g z = 0) (hH : mean h (k n g) z = 0) :
    rate (normSq h (k n g)) z =
      2 * traceL ((shape h (k n g) z).comp ((h z).inverse.comp (accel h n z))) := by
  have hd := ((B.shape_smooth.contDiffAt (B.isOpen.mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt
  have he := ((traceL (E := E)).hasFDerivAt.comp z (hd.clm_comp hd)).fderiv
  rw [rate,show normSq h (k n g) = traceL (E := E) ∘ fun y =>
    (shape h (k n g) y).comp (shape h (k n g) y) from rfl,he]
  change traceL ((shape h (k n g) z).comp (fderiv ℝ (shape h (k n g)) z (time E)) +
    (fderiv ℝ (shape h (k n g)) z (time E)).comp (shape h (k n g) z)) = _
  rw [map_add,B.shape_maximal hz hv hH,two_mul]
  exact congrArg (_ + ·) (LinearMap.trace_mul_comm ℝ _ _)

section Differentiated
variable (hS : S ⊆ U) (hu : UniqueDiffOn ℝ S) (hv : ∀ y ∈ S, ricci g y = 0)
    (hH : ∀ y ∈ S, mean h (k n g) y = 0)
include hS hH

omit hu in
theorem density_rate (hz : z ∈ S) (b : Basis ι ℝ E) : rate (density b h) z = 0 := by
  rw [rate,B.density_fderiv (hS hz),hH z hz,mul_zero,zero_mul]

include hu hv

theorem lapse_on (hz : z ∈ S) : laplacian h n z = n z * normSq h (k n g) z := by
  apply B.maximal_lapse_of_deriv (hS hz) (hv z hz)
  rw [fderiv_zero_on (hu z hz) hz ((B.mean_smooth.contDiffAt
    (B.isOpen.mem_nhds (hS hz))).differentiableAt (by simp)) hH,zero_apply]

omit hv in
/-- The time derivative of the slice Laplacian of the lapse. -/
theorem laplacian_rate (hz : z ∈ S) (b : OrthonormalBasis ι ℝ E) :
    rate (laplacian h n) z = laplacian h (rate n) z +
      spatialDivergence b.toBasis h (flux n h (k n g)) z := by
  have hU := hS hz
  have hm := B.isOpen.mem_nhds hU
  let ρ := density b.toBasis h
  let Φ := fun y => ρ y • grad h n y
  have hρ : ContDiffOn ℝ ∞ ρ U := B.density_smooth b.toBasis
  have hΦ : ContDiffOn ℝ ∞ Φ U := hρ.smul (B.grad_smooth B.lapse)
  have hf : ContDiffOn ℝ ∞ (flux n h (k n g)) U :=
    (contDiffOn_const.mul B.lapse).smul (B.shape_smooth.clm_apply (B.grad_smooth B.lapse))
  have hw := B.rate_smooth B.lapse
  have hr := B.rate_smooth hρ
  let D := fun y => traceL ((fderiv ℝ Φ y).comp (spaceL E))
  have hΦ' : ContDiffOn ℝ ∞ (fderiv ℝ Φ) U := hΦ.fderiv_of_isOpen B.isOpen (by simp)
  have hD : ContDiffOn ℝ ∞ D U :=
    (traceL (E := E)).contDiff.comp_contDiffOn (hΦ'.clm_comp contDiffOn_const)
  have h₀ : fderiv ℝ ρ z (time E) = 0 := B.density_rate hS hH hz b.toBasis
  have h₁ : fderiv ℝ (rate ρ) z = 0 := fderiv_zero_on (hu z hz) hz (B.differentiable hU hr)
    fun y hy => B.density_rate hS hH hy b.toBasis
  have he : laplacian h n =ᶠ[𝓝 z] fun y => (ρ y)⁻¹ * D y :=
    mem_of_superset hm fun y hy => B.laplacian_divergence B.lapse hy b
  have hp : ρ z ≠ 0 := (B.density_pos hU b.toBasis).ne'
  have hD' : fderiv ℝ D z (time E) =
      traceL ((fderiv ℝ (fun y => ρ y • grad h (rate n) y) z).comp (spaceL E)) +
      traceL ((fderiv ℝ (fun y => ρ y • flux n h (k n g) y) z).comp (spaceL E)) := by
    have hc : fderiv ℝ D z (time E) =
        traceL ((fderiv ℝ (fderiv ℝ Φ) z (time E)).comp (spaceL E)) := by
      have h := ((traceL (E := E)).hasFDerivAt.comp z ((B.differentiable hU hΦ').hasFDerivAt.clm_comp
        (hasFDerivAt_const (spaceL E) z))).fderiv
      rw [show D = traceL (E := E) ∘ fun y => (fderiv ℝ Φ y).comp (spaceL E) from rfl,h]
      change traceL ((fderiv ℝ Φ z).comp (0 : E →L[ℝ] ℝ × E) + _) = _
      rw [ContinuousLinearMap.comp_zero,zero_add]
      rfl
    have hs : (fderiv ℝ (fderiv ℝ Φ) z (time E)).comp (spaceL E) =
        (fderiv ℝ (fun y => fderiv ℝ Φ y (time E)) z).comp (spaceL E) := by
      apply ContinuousLinearMap.ext
      intro u
      have h := second_symm B.isOpen hΦ hU (space u) (time E)
      rw [(hasFDerivAt_eval (B.differentiable hU hΦ').hasFDerivAt (space u)).fderiv] at h
      exact h
    have hn : (fun y => fderiv ℝ Φ y (time E)) =ᶠ[𝓝 z] fun y => rate ρ y • grad h n y +
        (ρ y • grad h (rate n) y + ρ y • flux n h (k n g) y) := by
      filter_upwards [hm] with y hy
      rw [show Φ = fun y => ρ y • grad h n y from rfl,fderiv_fun_smul
        (B.differentiable hy hρ) (B.differentiable hy (B.grad_smooth B.lapse))]
      change ρ y • fderiv ℝ (grad h n) y (time E) + rate ρ y • grad h n y = _
      rw [B.gradient_evolution B.lapse hy,smul_add,add_comm]
      rfl
    have hg₁ := B.differentiable hU (B.grad_smooth B.lapse)
    have hg₂ : DifferentiableAt ℝ (fun y => ρ y • grad h (rate n) y) z :=
      B.differentiable hU (hρ.smul (B.grad_smooth hw))
    have hg₃ : DifferentiableAt ℝ (fun y => ρ y • flux n h (k n g) y) z :=
      B.differentiable hU (hρ.smul hf)
    have hg₀ : DifferentiableAt ℝ (fun y => rate ρ y • grad h n y) z :=
      (B.differentiable hU hr).smul hg₁
    have hz₀ : fderiv ℝ (fun y => rate ρ y • grad h n y) z = 0 := by
      rw [fderiv_fun_smul (B.differentiable hU hr) hg₁,h₁,show rate ρ z = 0 from h₀,zero_smul,zero_add]
      ext u <;> simp
    rw [hc,hs,hn.fderiv_eq,fderiv_fun_add hg₀ (hg₂.fun_add hg₃),hz₀,zero_add,
      fderiv_fun_add hg₂ hg₃,ContinuousLinearMap.add_comp,map_add]
  have hi : HasFDerivAt (fun y => (ρ y)⁻¹) (-(ρ z ^ 2)⁻¹ • fderiv ℝ ρ z) z :=
    (hasDerivAt_inv hp).comp_hasFDerivAt z (B.differentiable hU hρ).hasFDerivAt
  have hj : HasFDerivAt (fun y => (ρ y)⁻¹ * D y) _ z :=
    hi.mul (B.differentiable hU hD).hasFDerivAt
  rw [rate,he.fderiv_eq,hj.fderiv]
  change (ρ z)⁻¹ * fderiv ℝ D z (time E) + D z * (-(ρ z ^ 2)⁻¹ * fderiv ℝ ρ z (time E)) = _
  rw [h₀,mul_zero,mul_zero,add_zero,hD',mul_add,B.laplacian_divergence hw hU b]
  rfl

/-- Coordinate form of the differentiated lapse equation. -/
theorem differentiated (hz : z ∈ S) (b : OrthonormalBasis ι ℝ E) :
    -laplacian h (rate n) z + normSq h (k n g) z * rate n z =
      spatialDivergence b.toBasis h (flux n h (k n g)) z -
        2 * n z * traceL ((shape h (k n g) z).comp ((h z).inverse.comp (accel h n z))) := by
  have hU := hS hz
  have hm := B.isOpen.mem_nhds hU
  have hn := B.dn hU
  have hq := (B.normSq_smooth.contDiffAt hm).differentiableAt (by simp)
  have hl : DifferentiableAt ℝ (laplacian h n) z := by
    have hs : ContDiffOn ℝ ∞ (spatialDivergence b.toBasis h (grad h n)) U :=
      ((B.density_smooth b.toBasis).inv fun y hy => (B.density_pos hy b.toBasis).ne').mul
        ((traceL (E := E)).contDiff.comp_contDiffOn ((((B.density_smooth b.toBasis).smul
          (B.grad_smooth B.lapse)).fderiv_of_isOpen B.isOpen (by simp)).clm_comp contDiffOn_const))
    exact ((hs.congr fun y hy => B.laplacian_divergence B.lapse hy b).contDiffAt hm).differentiableAt
      (by simp)
  have h₀ := fderiv_zero_on (u := fun y => laplacian h n y - n y * normSq h (k n g) y) (hu z hz) hz
    (hl.sub (hn.mul hq)) fun y hy => sub_eq_zero.mpr (B.lapse_on hS hu hv hH hy)
  have h₁ := DFunLike.congr_fun h₀ (time E)
  have hc : HasFDerivAt (fun y => laplacian h n y - n y * normSq h (k n g) y) _ z :=
    hl.hasFDerivAt.sub (hn.hasFDerivAt.mul hq.hasFDerivAt)
  rw [hc.fderiv] at h₁
  change rate (laplacian h n) z - (n z * rate (normSq h (k n g)) z +
    normSq h (k n g) z * rate n z) = 0 at h₁
  rw [B.laplacian_rate hS hu hH hz b,B.normSq_maximal hU (hv z hz) (hH z hz)] at h₁
  linarith only [h₁]

end Differentiated
end Block
end Curvature.NormalFoliation
