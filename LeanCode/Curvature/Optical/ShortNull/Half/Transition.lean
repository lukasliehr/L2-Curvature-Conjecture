import Curvature.Heat.Setting.Metric
import Curvature.Measure.Transport
import Curvature.Optical.ShortNull.Half.Norm
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Chart independence of the scalar form and its half norm

For `st:short-null:setting` (3). A diffeomorphism of the plane which is an
isometry of the two metrics preserves the areas, and pullback is a bijection
of compact tests which preserves both parts of the energy. It extends to a
unitary equivalence of the two closed forms, so resolvents, fourth roots,
interpolation norms and half norms agree.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Topology InnerProductSpace ContDiff Manifold Matrix
noncomputable section

namespace Curvature.Optical.ShortNull
open Heat Heat.PlaneScalar
open Heat.Plane (Comparable X Mat transform)
open Sobolev (axis sum_coord_axis)

/-- An isometry of two planes in their global charts. -/
structure PlaneIso {c₁ c₂ : ℝ} (P₁ : Comparable c₁) (P₂ : Comparable c₂) where
  map : Diffeomorph 𝓘(ℝ,X) 𝓘(ℝ,X) X X ∞
  isometry : ∀ x u v, P₁.g x u v = P₂.g (map x) (fderiv ℝ map x u) (fderiv ℝ map x v)

namespace PlaneIso
variable {c₁ c₂ : ℝ} {P₁ : Comparable c₁} {P₂ : Comparable c₂} (φ : PlaneIso P₁ P₂)

theorem smooth : ContDiff ℝ ∞ φ.map := φ.map.contMDiff.contDiff
theorem smooth_symm : ContDiff ℝ ∞ φ.map.symm := φ.map.symm.contMDiff.contDiff

theorem embedding : MeasurableEmbedding φ.map := φ.map.toHomeomorph.measurableEmbedding

/-- The two areas correspond. -/
theorem preserving : MeasurePreserving φ.map P₁.μ P₂.μ := by
  have h := Transport.metric_volume φ.map P₁.riemannian.toSmoothMetric
    P₂.riemannian.toSmoothMetric (funext fun x => by
      ext u v
      rw [inducedField_apply,mfderiv_eq_fderiv]
      exact (φ.isometry x u v).symm)
    (EuclideanSpace.basisFun (Fin 2) ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ)
  rwa [P₁.volume_eq,P₂.volume_eq] at h

/-- The transposed Jacobian matrix. -/
def jacobian (x : X) : Mat := Matrix.of fun i k => fderiv ℝ φ.map x (axis i) k

theorem matrix_eq (x : X) :
    P₁.matrix x = φ.jacobian x * P₂.matrix (φ.map x) * (φ.jacobian x)ᵀ := by
  ext i j
  have h (k : Fin 2) : fderiv ℝ φ.map x (axis k) = ∑ l, φ.jacobian x k l • axis l :=
    (sum_coord_axis _).symm
  rw [Comparable.matrix,Matrix.of_apply,φ.isometry,h i,h j]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Comparable.matrix,Matrix.of_apply,
    Fin.sum_univ_two,map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

theorem jacobian_det (x : X) : IsUnit (φ.jacobian x).det := by
  have h := (P₁.det_pos x).ne'
  rw [φ.matrix_eq,Matrix.det_mul,Matrix.det_mul] at h
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (left_ne_zero_of_mul h))

theorem inverse_eq (x : X) :
    (φ.jacobian x)ᵀ * (P₁.matrix x)⁻¹ * φ.jacobian x = (P₂.matrix (φ.map x))⁻¹ := by
  have h := φ.jacobian_det x
  have ht : IsUnit ((φ.jacobian x)ᵀ).det := by rwa [Matrix.det_transpose]
  rw [φ.matrix_eq,Matrix.mul_inv_rev,Matrix.mul_inv_rev,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ht,Matrix.one_mul,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ h,
    Matrix.mul_one]

private theorem pair_transform (A Q : Mat) (z w : Fin 2 → ℂ) :
    ∑ i, ∑ j, (A i j : ℂ) * inner ℂ (transform Q w j) (transform Q z i) =
      ∑ i, ∑ j, ((Qᵀ * A * Q) i j : ℂ) * inner ℂ (w j) (z i) := by
  simp only [transform,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_apply,Matrix.transpose_apply,
    Fin.sum_univ_two,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.ofReal_add,Complex.ofReal_mul]
  ring

theorem formPair (x : X) (z w : Fin 2 → ℂ) :
    P₁.formPair x (transform (φ.jacobian x) z) (transform (φ.jacobian x) w) =
      P₂.formPair (φ.map x) z w := by
  rw [Comparable.formPair,pair_transform,φ.inverse_eq]
  rfl

/-- The coordinate differential of a pullback. -/
theorem differential {f : X → ℂ} (hf : ContDiff ℝ ∞ f) (x : X) :
    (fun i => fderiv ℝ (f ∘ φ.map) x (axis i)) =
      transform (φ.jacobian x) fun i => fderiv ℝ f (φ.map x) (axis i) := by
  funext i
  have h : fderiv ℝ φ.map x (axis i) = ∑ l, φ.jacobian x i l • axis l := (sum_coord_axis _).symm
  rw [fderiv_comp x (hf.differentiable (by simp) _) (φ.smooth.differentiable (by simp) x),
    ContinuousLinearMap.comp_apply,h,map_sum]
  exact Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans (Complex.coe_smul _ _).symm

/-- Pullback of compact tests. -/
def pullTest : Test ≃ₗ[ℂ] Test where
  toFun f := ⟨f ∘ φ.map,f.contDiff.comp φ.smooth,
    f.hasCompactSupport.comp_homeomorph φ.map.toHomeomorph,Set.subset_univ _⟩
  invFun f := ⟨f ∘ φ.map.symm,f.contDiff.comp φ.smooth_symm,
    f.hasCompactSupport.comp_homeomorph φ.map.symm.toHomeomorph,Set.subset_univ _⟩
  left_inv f := by ext x; exact congrArg f (φ.map.apply_symm_apply x)
  right_inv f := by ext x; exact congrArg f (φ.map.symm_apply_apply x)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem pullTest_apply (f : Test) (x : X) : φ.pullTest f x = f (φ.map x) := rfl

/-- Both the mass and the energy of tests are preserved. -/
theorem test_inner (f g : Test) :
    inner ℂ (lift P₁ (φ.pullTest g)) (lift P₁ (φ.pullTest f)) =
      inner ℂ (lift P₂ g) (lift P₂ f) := by
  rw [PlaneScalar.test_inner,PlaneScalar.test_inner]
  congr 1
  · exact φ.preserving.integral_comp φ.embedding fun y => inner ℂ (g y) (f y)
  · rw [← φ.preserving.integral_comp φ.embedding]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [← φ.formPair,← φ.differential f.contDiff,← φ.differential g.contDiff]
    rfl

theorem test_norm (f : Test) : ‖lift P₁ (φ.pullTest f)‖ = ‖lift P₂ f‖ := by
  have h := φ.test_inner f f
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast h)

/-- Pullback on the completed form domains. -/
def domain : V₀ P₂ ≃ₗᵢ[ℂ] V₀ P₁ :=
  haveI := (completion P₁).2.2.1
  haveI := (completion P₂).2.2.1
  φ.pullTest.extendOfIsometry (lift P₂) (lift P₁) (completion P₂).2.1 (completion P₁).2.1
    φ.test_norm

theorem domain_lift (f : Test) : φ.domain (lift P₂ f) = lift P₁ (φ.pullTest f) :=
  haveI := (completion P₁).2.2.1
  haveI := (completion P₂).2.2.1
  LinearEquiv.extendOfIsometry_eq φ.pullTest (lift P₂) (lift P₁) (completion P₂).2.1
    (completion P₁).2.1 φ.test_norm f

theorem preserving_symm : MeasurePreserving φ.map.symm P₂.μ P₁.μ :=
  φ.preserving.symm φ.map.toHomeomorph.toMeasurableEquiv

/-- Pullback on the scalar Hilbert spaces. -/
def pivot : Lp ℂ 2 P₂.μ ≃ₗᵢ[ℂ] Lp ℂ 2 P₁.μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ φ.map φ.preserving) <| by
    intro u
    refine ⟨Lp.compMeasurePreservingₗᵢ ℂ φ.map.symm φ.preserving_symm u,Lp.ext ?_⟩
    have h₁ := Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreservingₗᵢ ℂ φ.map.symm φ.preserving_symm u) φ.preserving
    have h₂ := φ.preserving.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving u φ.preserving_symm)
    refine h₁.trans (h₂.trans (.of_forall fun x => ?_))
    exact congrArg u (φ.map.symm_apply_apply x)

theorem pivot_ae (u : Lp ℂ 2 P₂.μ) : ⇑(φ.pivot u) =ᵐ[P₁.μ] u ∘ φ.map :=
  Lp.coeFn_compMeasurePreserving u φ.preserving

/-- The unitary equivalence of the two closed scalar forms. -/
def formIso : FormIso (form P₂) (form P₁) where
  pivot := φ.pivot
  domain := φ.domain
  commutes v := (completion P₂).2.1.induction_on v
    (isClosed_eq (φ.pivot.continuous.comp (form P₂).iota.continuous)
      ((form P₁).iota.continuous.comp φ.domain.continuous)) fun f => by
    rw [φ.domain_lift]
    apply Lp.ext
    have h := φ.preserving.quasiMeasurePreserving.ae_eq_comp (form_lift P₂ f)
    exact (φ.pivot_ae _).trans (h.trans (form_lift P₁ (φ.pullTest f)).symm)

/-- Variational uniqueness identifies the resolvents in the two charts. -/
theorem resolvent (u : Lp ℂ 2 P₂.μ) :
    φ.pivot ((form P₂).resolvent u) = (form P₁).resolvent (φ.pivot u) := φ.formIso.resolvent u

theorem quarter (u : Lp ℂ 2 P₂.μ) :
    φ.pivot ((form P₂).quarter u) = (form P₁).quarter (φ.pivot u) := φ.formIso.quarter u

theorem pair_size (u : Lp ℂ 2 P₂.μ) :
    (form P₁).pair.size (1/2) (φ.pivot u) = (form P₂).pair.size (1/2) u := φ.formIso.pair_size u

/-- The half norm does not depend on the chart, for every scalar function. -/
theorem half {𝕂 : Type*} [RCLike 𝕂] (f : X → 𝕂) :
    ShortNull.half P₁ (f ∘ φ.map) = ShortNull.half P₂ f := by
  by_cases hf : MemLp f 2 P₂.μ
  · have h₂ := memLp_complexify.mpr hf
    have h₁ : MemLp (complexify (f ∘ φ.map)) 2 P₁.μ := h₂.comp_measurePreserving φ.preserving
    rw [half_of_memLp P₁ h₁,half_of_memLp P₂ h₂,← φ.formIso.rangeSize]
    exact congrArg _ (Lp.ext (h₁.coeFn_toLp.trans ((φ.pivot_ae _).trans
      (φ.preserving.quasiMeasurePreserving.ae_eq_comp h₂.coeFn_toLp)).symm))
  · have h₁ : ¬MemLp (f ∘ φ.map) 2 P₁.μ := by
      intro h
      have hh := h.comp_measurePreserving φ.preserving_symm
      refine hf (hh.ae_eq (.of_forall fun x => ?_))
      exact congrArg f (φ.map.apply_symm_apply x)
    rw [half_top P₁ h₁,half_top P₂ hf]

end PlaneIso
end Curvature.Optical.ShortNull
