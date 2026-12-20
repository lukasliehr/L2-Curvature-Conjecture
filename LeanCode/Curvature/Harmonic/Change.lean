import Curvature.Harmonic.Condition
import Curvature.Harmonic.Laplacian

/-!
# Equations and operator norms for changes of harmonic coordinates

`st:fd019-1:harmonic-chart-map`. The two bounds on the Jacobian hold on
the actual chart overlap. The second derivative equation is componentwise.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic

open Atlas Chart
open RicciCoordinates (Metric₁ part laplace raisedGauge)

local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {p : M}
    {χ ξ : OpenPartialHomeomorph M X} {Λ : ℝ}

private def gramLinear : Form X →L[ℝ] RicciCoordinates.Mat 3 :=
  LinearMap.toContinuousLinearMap {
    toFun A := Matrix.of fun i j => A (Sobolev.axis i) (Sobolev.axis j)
    map_add' _ _ := by ext; rfl
    map_smul' _ _ := by ext; rfl }

theorem coordinate_metric (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M) :
    Metric₁ (metricMatrix χ g) χ.target := by
  refine ⟨χ.open_target, gramLinear.contDiff.comp_contDiffOn
    ((hg.chart_metric hχ).smooth.of_le (by simp)), ?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := χ.surjOn hy
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← gram_metricMatrix]
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · rw [Matrix.isHermitian_iff_isSymm]
    apply Matrix.IsSymm.ext
    intro i j
    rw [gram_apply, gram_apply]
    exact (hg.chart_metric hχ).symm _ (χ.map_source hz) _ _
  · intro v hv
    rw [star_trivial, gram, LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
    rw [show (coefficients χ g (χ z)).toBilinForm (b.equivFun.symm v) (b.equivFun.symm v) =
      coefficients χ g (χ z) (b.equivFun.symm v) (b.equivFun.symm v) from rfl, coefficients_apply hχ hz]
    exact hg.positive _ _ ((map_ne_zero_iff _ (differential hχ hz).symm.injective).mpr
      ((map_ne_zero_iff _ b.equivFun.symm.injective).mpr hv))

theorem laplace_local {u v : X → ℝ} {a : X} (he : u =ᶠ[𝓝 a] v)
    (G : X → RicciCoordinates.Mat 3) : laplace G u a = laplace G v a := by
  unfold laplace
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  unfold part
  refine congrArg (fun L : X →L[ℝ] ℝ => L _) (Filter.EventuallyEq.fderiv_eq ?_)
  filter_upwards [he.eventuallyEq_nhds] with x hx
  rw [hx.fderiv_eq]

theorem laplace_chart (hg : IsRiemannian I g)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    {U : Set M} (ho : IsOpen U) {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ,ℝ) 2 f U) (hu : p ∈ U) :
    laplace (metricMatrix χ g) (f ∘ χ.symm) (χ p) = laplacian hg f p := by
  rw [laplacian_formula hg hχ hp ho hf hu]
  simp only [laplace, RicciCoordinates.flux, RicciCoordinates.density,
    part, RicciCoordinates.axis, Sobolev.axis, Finset.mul_sum, mul_assoc]

def HarmonicCoordinates (hg : IsRiemannian I g) (χ : OpenPartialHomeomorph M X) : Prop :=
  ∀ i : Fin 3, ∀ x ∈ χ.source, laplacian hg (fun z => χ z i) x = 0

def Comparison (g : BilinearField I M) (χ : OpenPartialHomeomorph M X) (Λ : ℝ) : Prop :=
  ∀ y ∈ χ.target, ∀ v : X, Λ⁻¹ * ‖v‖ ^ 2 ≤ coefficients χ g y v v ∧
    coefficients χ g y v v ≤ Λ * ‖v‖ ^ 2

omit [IsManifold I ∞ M] in
theorem coordinate_smooth (hχ : χ ∈ maximalAtlas I ∞ M) (i : Fin 3) :
    ContMDiffOn I 𝓘(ℝ,ℝ) 2 (fun z => χ z i) χ.source :=
  (EuclideanSpace.proj i : X →L[ℝ] ℝ).contDiff.contMDiff.comp_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas hχ).of_le
      (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))

theorem gauge_zero (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hp : p ∈ χ.source) (hh : HarmonicCoordinates hg χ) :
    ∀ j, RicciCoordinates.gauge (metricMatrix χ g) j (χ p) = 0 := by
  apply ((coordinate_metric hg hχ).harmonic_iff (χ.map_source hp)).mp
  intro i
  have he : (fun y : X => y i) =ᶠ[𝓝 (χ p)] (fun z => χ z i) ∘ χ.symm := by
    filter_upwards [χ.open_target.eventually_mem (χ.map_source hp)] with y hy
    rw [Function.comp_apply,χ.right_inv hy]
  rw [laplace_local he, laplace_chart hg hχ hp χ.open_source (coordinate_smooth hχ i) hp]
  exact hh i p hp

omit [IsManifold I ∞ M] in
theorem transition_bound (hΛ : 1 ≤ Λ)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hξ : ξ ∈ maximalAtlas I ∞ M)
    (hp : p ∈ χ.source) (hp' : p ∈ ξ.source)
    (hc : Comparison g χ Λ) (hd : Comparison g ξ Λ) :
    ‖fderiv ℝ (ξ ∘ χ.symm) (χ p)‖ ≤ Λ := by
  have hpos := zero_lt_one.trans_le hΛ
  refine ContinuousLinearMap.opNorm_le_bound _ hpos.le fun v => ?_
  have h := (hd _ (ξ.map_source hp') (fderiv ℝ (ξ ∘ χ.symm) (χ p) v)).1
  rw [← coefficients_transition hχ hp hξ hp'] at h
  have hh := h.trans (hc _ (χ.map_source hp) v).2
  rw [inv_mul_le_iff₀ hpos] at hh
  exact le_of_sq_le_sq (by rw [mul_pow, sq Λ, mul_assoc]; exact hh)
    (mul_nonneg hpos.le (norm_nonneg _))

omit [IsManifold I ∞ M] in
theorem reverse_transition (hχ : χ ∈ maximalAtlas I ∞ M) (hξ : ξ ∈ maximalAtlas I ∞ M)
    (hp : p ∈ χ.source) (hp' : p ∈ ξ.source) :
    (fderiv ℝ (ξ ∘ χ.symm) (χ p)).IsInvertible ∧
    (fderiv ℝ (ξ ∘ χ.symm) (χ p)).inverse = fderiv ℝ (χ ∘ ξ.symm) (ξ p) := by
  let L := fderiv ℝ (ξ ∘ χ.symm) (χ p)
  let R := fderiv ℝ (χ ∘ ξ.symm) (ξ p)
  have he : L.comp R = ContinuousLinearMap.id ℝ X := by
    ext1 v
    rw [ContinuousLinearMap.comp_apply, show L = _ from rfl, show R = _ from rfl,
      transition_apply hχ hp hξ hp', transition_apply hξ hp' hχ hp,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have he' : R.comp L = ContinuousLinearMap.id ℝ X := by
    ext1 v
    rw [ContinuousLinearMap.comp_apply, show L = _ from rfl, show R = _ from rfl,
      transition_apply hχ hp hξ hp', transition_apply hξ hp' hχ hp,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  exact ⟨ContinuousLinearMap.IsInvertible.of_inverse he he', ContinuousLinearMap.inverse_eq he he'⟩

theorem harmonic_chart_map (hg : IsRiemannian I g) (hΛ : 1 ≤ Λ)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hξ : ξ ∈ maximalAtlas I ∞ M)
    (h₁ : HarmonicCoordinates hg χ) (h₂ : HarmonicCoordinates hg ξ)
    (hc : Comparison g χ Λ) (hd : Comparison g ξ Λ)
    (hp : p ∈ χ.source) (hp' : p ∈ ξ.source) :
    let T := ξ ∘ χ.symm
    let L := fderiv ℝ T (χ p)
    L.IsInvertible ∧ ‖L‖ ≤ Λ ∧ ‖L.inverse‖ ≤ Λ ∧
    ∀ k : Fin 3, (∑ i, ∑ j, (metricMatrix χ g (χ p))⁻¹ i j *
      part i (part j (fun z => T z k)) (χ p)) = 0 := by
  obtain ⟨hi,hr⟩ := reverse_transition hχ hξ hp hp'
  refine ⟨hi,transition_bound hΛ hχ hξ hp hp' hc hd,
    hr.symm ▸ transition_bound hΛ hξ hχ hp' hp hd hc, fun k => ?_⟩
  let O := χ.target ∩ χ.symm ⁻¹' ξ.source
  have ho : IsOpen O := χ.isOpen_inter_preimage_symm ξ.open_source
  have hx : χ p ∈ O := ⟨χ.map_source hp, by simpa [χ.left_inv hp] using hp'⟩
  have hm := coordinate_metric hg hχ
  have hm' : Metric₁ (metricMatrix χ g) O :=
    ⟨ho,hm.regular.mono inter_subset_left,fun y hy => hm.pos y hy.1⟩
  have hf : ContDiffOn ℝ 2 ((fun z => ξ z k) ∘ χ.symm) O := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (coordinate_smooth hξ k).comp
      (((contMDiffOn_symm_of_mem_maximalAtlas hχ).of_le
        (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).mono inter_subset_left)
      (fun z hz => hz.2)
  have he := hm'.laplace_formula hx hf
  rw [laplace_chart hg hχ hp ξ.open_source (coordinate_smooth hξ k) hp', h₂ k p hp'] at he
  have hz := gauge_zero hg hχ hp h₁
  simp only [raisedGauge, hz, mul_zero, Finset.sum_const_zero, zero_mul, sub_zero] at he
  exact he.symm

end Curvature.Harmonic
