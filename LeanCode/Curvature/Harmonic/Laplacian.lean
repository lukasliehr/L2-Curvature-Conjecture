import Curvature.Harmonic.Chart
import Curvature.Measure.ChartDensity.Euclidean
import Curvature.Geometry.RegularSections

/-!
# The scalar Laplacian in a Riemannian chart

Part 3, `st:harmonic-a:laplacian`. The open set of regularity may
be smaller than the chart source. All derivatives use the germs at
the chosen point, so no regularity of an extension outside the open
set is required.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Bundle
open scoped ContDiff Topology Manifold

noncomputable section

namespace Curvature.Harmonic

open Atlas Chart

section General

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {g : BilinearField 𝓘(ℝ,E) M}
    {χ : OpenPartialHomeomorph M E} {f : M → ℝ} {p : M} {U : Set M}
    {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "I" => 𝓘(ℝ,E)

theorem gradient_pairing_chart (hg : SmoothMetric I g)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f p) (u : E) :
    coefficients χ g (χ p) (vectorCoords χ (gradient I g f) (χ p)) u =
      fderiv ℝ (f ∘ χ.symm) (χ p) u := by
  have hi := (contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hp)).mdifferentiableAt
    (by simp)
  have he := mfderiv_comp_of_eq hf hi (χ.left_inv hp)
  rw [mfderiv_eq_fderiv,χ.left_inv hp] at he
  rw [coefficients_apply hχ hp,vectorCoords_apply hχ hp,
    ContinuousLinearEquiv.symm_apply_apply,hg.gradient_pairing,he]
  rfl

theorem gradient_formula (hg : SmoothMetric I g)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f p) (b : Basis ι ℝ E) (i : ι) :
    b.repr (vectorCoords χ (gradient I g f) (χ p)) i =
      ∑ j, (gram (coefficients χ g (χ p)) b)⁻¹ i j * fderiv ℝ (f ∘ χ.symm) (χ p) (b j) := by
  rw [(hg.chart_metric hχ).coord_inverse_gram (χ.map_source hp) b]
  simp_rw [gradient_pairing_chart hg hχ hp hf]

theorem gradient_coords (hg : SmoothMetric I g)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f p) :
    vectorCoords χ (gradient I g f) (χ p) =
      (coefficients χ g (χ p)).inverse (fderiv ℝ (f ∘ χ.symm) (χ p)) := by
  have h := (hg.chart_metric hχ).invertible _ (χ.map_source hp)
  apply h.injective
  rw [h.self_apply_inverse]
  exact ContinuousLinearMap.ext (gradient_pairing_chart hg hχ hp hf)

theorem gradient_regular (hg : SmoothMetric I g) (ho : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ,ℝ) 2 f U) : ContMDiffOn I (I).tangent 1 (T% (gradient I g f)) U := by
  letI := FiniteDimensional.complete ℝ E
  refine (regularOn_iff_coords (by convert! ENat.natCast_le_of_coe_top_le_withTop le_rfl 2 using 1)
    ho).mpr ?_
  intro χ hχ
  have ht := χ.isOpen_inter_preimage_symm ho
  have hc : ContDiffOn ℝ 2 (f ∘ χ.symm) (χ.target ∩ χ.symm ⁻¹' U) :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp
      (((contMDiffOn_symm_of_mem_maximalAtlas hχ).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).mono inter_subset_left)
      inter_subset_right)
  have hi := ((hg.chart_metric hχ).smooth_inverse.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).mono
    (show χ.target ∩ χ.symm ⁻¹' U ⊆ χ.target from inter_subset_left)
  refine (hi.clm_apply (hc.fderiv_of_isOpen ht (by norm_num))).congr ?_
  intro y hy
  obtain ⟨x,hx,rfl⟩ := χ.surjOn hy.1
  have hu : x ∈ U := by
    have H : χ.symm (χ x) ∈ U := hy.2
    rwa [χ.left_inv hx] at H
  exact gradient_coords hg hχ hx ((hf.contMDiffAt (ho.mem_nhds hu)).mdifferentiableAt (by simp))

theorem density_chart (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hp : p ∈ χ.source) (b : OrthonormalBasis ι ℝ E) :
    metricDensity b (coefficients χ g (χ p)) =
      Real.sqrt (gram (coefficients χ g (χ p)) b.toBasis).det := by
  refine metricDensity_of_positive b ((hg.chart_metric hχ).symm _ (χ.map_source hp)) ?_
  intro v hv
  rw [coefficients_apply hχ hp]
  exact hg.positive _ _ ((map_ne_zero_iff _ (differential hχ hp).symm.injective).mpr hv)

theorem divergence_gradient (hg : IsRiemannian I g)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (ho : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ,ℝ) 2 f U) (hu : p ∈ U)
    (b : OrthonormalBasis ι ℝ E) :
    let G := fun y => gram (coefficients χ g y) b.toBasis
    hg.divergence (gradient I g f) p =
      (Real.sqrt (G (χ p)).det)⁻¹ * ∑ i, fderiv ℝ (fun y =>
        Real.sqrt (G y).det * ∑ j, (G y)⁻¹ i j * fderiv ℝ (f ∘ χ.symm) y (b j)) (χ p) (b i) := by
  let V := gradient I g f
  let Z := fun y => metricDensity b (coefficients χ g y) • vectorCoords χ V y
  have hv := ((gradient_regular hg.toSmoothMetric ho hf).contMDiffAt
    (ho.mem_nhds hu)).mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ Z (χ p) := by
    have hD := ((hg.chart_metric hχ).density_smooth b).contDiffAt
      (χ.open_target.mem_nhds (χ.map_source hp))
    exact (hD.differentiableAt (by simp)).smul (differentiableAt_vectorCoords hχ hp hv)
  dsimp only
  rw [hg.divergence_formula hχ hp hv b,density_chart hg hχ hp b,traceL_eq_sum _ b.toBasis]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  let L := (b.toBasis.coord i).toContinuousLinearMap
  have he : (fun y => Real.sqrt (gram (coefficients χ g y) b.toBasis).det *
      ∑ j, (gram (coefficients χ g y) b.toBasis)⁻¹ i j * fderiv ℝ (f ∘ χ.symm) y (b j)) =ᶠ[𝓝 (χ p)]
      L ∘ Z := by
    have hx : χ p ∈ χ.target ∩ χ.symm ⁻¹' U :=
      ⟨χ.map_source hp, show χ.symm (χ p) ∈ U by rwa [χ.left_inv hp]⟩
    filter_upwards [(χ.isOpen_inter_preimage_symm ho).mem_nhds hx] with y hy
    obtain ⟨x,hx,rfl⟩ := χ.surjOn hy.1
    have hx' : x ∈ U := by
      have H : χ.symm (χ x) ∈ U := hy.2
      rwa [χ.left_inv hx] at H
    have ht := (hf.contMDiffAt (ho.mem_nhds hx')).mdifferentiableAt (by simp)
    rw [Function.comp_apply, show Z (χ x) =
        metricDensity b (coefficients χ g (χ x)) • vectorCoords χ V (χ x) from rfl,
      map_smul, density_chart hg hχ hx b]
    exact congrArg (Real.sqrt (gram (coefficients χ g (χ x)) b.toBasis).det * ·)
      (gradient_formula hg.toSmoothMetric hχ hx ht b.toBasis i).symm
  rw [he.fderiv_eq, (L.hasFDerivAt.comp (χ p) hd.hasFDerivAt).fderiv]
  rfl

end General

section Three

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ,X) ∞ M]
    {g : BilinearField 𝓘(ℝ,X) M} {χ : OpenPartialHomeomorph M X}
    {f : M → ℝ} {p : M} {U : Set M}

local notation "I" => 𝓘(ℝ,X)

omit [IsManifold 𝓘(ℝ,X) ∞ M] in
theorem gram_metricMatrix (χ : OpenPartialHomeomorph M X) (g : BilinearField I M) (y : X) :
    gram (coefficients χ g y) (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis = metricMatrix χ g y := by
  ext i j
  rw [gram_apply,metricMatrix,Matrix.of_apply]
  simp [Sobolev.axis]

theorem laplacian_formula (hg : IsRiemannian I g)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (ho : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ,ℝ) 2 f U) (hu : p ∈ U) :
    laplacian hg f p = (Real.sqrt (metricMatrix χ g (χ p)).det)⁻¹ *
      ∑ i : Fin 3, fderiv ℝ (fun y => Real.sqrt (metricMatrix χ g y).det *
        ∑ j : Fin 3, (metricMatrix χ g y)⁻¹ i j *
          fderiv ℝ (f ∘ χ.symm) y (Sobolev.axis j)) (χ p) (Sobolev.axis i) := by
  have he := divergence_gradient hg hχ hp ho hf hu (EuclideanSpace.basisFun (Fin 3) ℝ)
  simpa only [laplacian,gram_metricMatrix,EuclideanSpace.basisFun_apply,Sobolev.axis] using he

theorem laplacian_inChart (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hp : p ∈ χ.source) (hf : ContMDiffOn I 𝓘(ℝ,ℝ) 2 f χ.source) :
    laplacian hg f p = (Real.sqrt (metricMatrix χ g (χ p)).det)⁻¹ *
      ∑ i : Fin 3, fderiv ℝ (fun y => Real.sqrt (metricMatrix χ g y).det *
        ∑ j : Fin 3, (metricMatrix χ g y)⁻¹ i j *
          fderiv ℝ (f ∘ χ.symm) y (Sobolev.axis j)) (χ p) (Sobolev.axis i) :=
  laplacian_formula hg hχ hp χ.open_source hf hp

end Three

end Curvature.Harmonic
