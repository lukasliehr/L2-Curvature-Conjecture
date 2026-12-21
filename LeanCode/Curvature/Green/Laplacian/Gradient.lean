import Curvature.Geometry.Bochner.Tensor
import Curvature.Harmonic.Laplacian

/-!
# Raising a C¹ differential and taking its covariant derivative

For `st:green:conventions` (4), use the metric compatibility identity
on the gradient itself. Only two derivatives of the scalar enter.
The open scalar domain may be smaller than the chart.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Green

open Atlas Chart
open Harmonic (X laplacian)
local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {χ : OpenPartialHomeomorph M X} {p : M} {f : M → ℝ} {U : Set M}
    {g : BilinearField I M} [Fintype ι] [DecidableEq ι]

theorem scalarGradient_deriv₂ {K : X → Form X} {D : Set X} {u : X → ℝ}
    (hK : IsMetricOn K D) (hu : ContDiffOn ℝ 2 u D) {x : X} (hx : x ∈ D) (v : X) :
    fderiv ℝ (scalarGradient K u) x v + christoffel K x v (scalarGradient K u x) =
      (K x).inverse (scalarHessian K u x v) := by
  have hn := hK.isOpen.mem_nhds hx
  have h₁ := hu.fderiv_of_isOpen hK.isOpen (m := 1) (by norm_num)
  have hc : ContDiffOn ℝ 1 (scalarGradient K u) D :=
    (hK.smooth_inverse.of_le (by simp)).clm_apply h₁
  have hd := ((hK.smooth.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have hα := ((h₁.contDiffAt hn).differentiableAt one_ne_zero).hasFDerivAt
  have hV := ((hc.contDiffAt hn).differentiableAt one_ne_zero).hasFDerivAt
  have he : K x (fderiv ℝ (scalarGradient K u) x v) +
      fderiv ℝ K x v (scalarGradient K u x) = fderiv ℝ (fderiv ℝ u) x v :=
    DFunLike.congr_fun (hasFDerivAt_unique_on (hK.isOpen.uniqueDiffOn _ hx) hx
      (hd.clm_apply hV) hα (fun _ hy => hK.scalarGradient_pairing u hy)) v
  apply (hK.invertible x hx).injective
  rw [(hK.invertible x hx).self_apply_inverse,map_add]
  ext w
  rw [add_apply,scalarHessian,oneFormD_apply,← he,add_apply,hK.compatible hx,
    hK.scalarGradient_pairing u hx]
  abel

omit [IsManifold I ∞ M] in
theorem scalar_coords₂ (hχ : χ ∈ maximalAtlas I ∞ M)
    (hf : ContMDiffOn I R 2 f U) : ContDiffOn ℝ 2 (f ∘ χ.symm) (χ.target ∩ χ.symm ⁻¹' U) :=
  contMDiffOn_iff_contDiffOn.mp (hf.comp
    (((contMDiffOn_symm_of_mem_maximalAtlas hχ).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).mono inter_subset_left)
    inter_subset_right)

theorem gradient_deriv₂ (hg : SmoothMetric I g)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (ho : IsOpen U) (hf : ContMDiffOn I R 2 f U) (hu : p ∈ U) (v : TangentSpace I p) :
    differential hχ hp (hg.vectorDerivative (gradient I g f) p v) =
      (coefficients χ g (χ p)).inverse
        (scalarHessian (coefficients χ g) (f ∘ χ.symm) (χ p) (differential hχ hp v)) := by
  have hd := ((Harmonic.gradient_regular hg ho hf).contMDiffAt
    (ho.mem_nhds hu)).mdifferentiableAt (by simp)
  have hx : χ p ∈ χ.target ∩ χ.symm ⁻¹' U :=
    ⟨χ.map_source hp,by rw [mem_preimage,χ.left_inv hp]; exact hu⟩
  have ht := χ.isOpen_inter_preimage_symm ho
  have he : vectorCoords χ (gradient I g f) =ᶠ[𝓝 (χ p)]
      scalarGradient (coefficients χ g) (f ∘ χ.symm) := by
    filter_upwards [ht.mem_nhds hx] with y hy
    obtain ⟨q,hq,rfl⟩ := χ.surjOn hy.1
    have hu' : q ∈ U := by
      have hh : χ.symm (χ q) ∈ U := hy.2
      rwa [χ.left_inv hq] at hh
    exact Harmonic.gradient_coords hg hχ hq ((hf.contMDiffAt (ho.mem_nhds hu')).mdifferentiableAt
      (by simp))
  rw [hg.vectorDerivative_inChart hχ hp hd,← vectorCoords_apply hχ hp,
    he.fderiv_eq (𝕜 := ℝ),he.eq_of_nhds]
  exact scalarGradient_deriv₂ ((hg.chart_metric hχ).mono ht inter_subset_left)
    (scalar_coords₂ hχ hf) hx _

theorem laplace_chart₂ (hg : IsRiemannian I g)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (ho : IsOpen U) (hf : ContMDiffOn I R 2 f U) (hu : p ∈ U) :
    laplacian hg f p = scalarLaplace (coefficients χ g) (f ∘ χ.symm) (χ p) := by
  let e := differential hχ hp
  let D := hg.vectorDerivative (gradient I g f) p
  let K := (coefficients χ g (χ p)).inverse.comp
    (scalarHessian (coefficients χ g) (f ∘ χ.symm) (χ p))
  have he : e.toLinearEquiv.conj D.toLinearMap = K.toLinearMap := by
    apply LinearMap.ext
    intro w
    change e (D (e.symm w)) = K w
    exact (gradient_deriv₂ hg.toSmoothMetric hχ hp ho hf hu (e.symm w)).trans
      (congrArg K (e.apply_symm_apply w))
  exact (LinearMap.trace_conj' D.toLinearMap e.toLinearEquiv).symm.trans
    (congrArg (LinearMap.trace ℝ X) he)

end Curvature.Green
