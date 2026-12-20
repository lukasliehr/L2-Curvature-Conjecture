import Curvature.Angular.Identity.Hermitian

/-!
# Real and imaginary parts of a tangent field

Lemma 80.60 (`st:p1-sphere:identity`), final part. The same real mask acts
on both fields. We take real parts under the integral only after proving
absolute convergence. The norm calculation uses the Hermitian lengths
in the coefficient space and the unnormalised surface measure.
-/

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Curvature.Angular

variable {𝕜 : Type*} [RCLike 𝕜]

def reVec (v : Vec 𝕜) : Space := WithLp.toLp 2 fun i => RCLike.re (v i)

def imVec (v : Vec 𝕜) : Space := WithLp.toLp 2 fun i => RCLike.im (v i)

@[simp] theorem reVec_apply (v : Vec 𝕜) (i : Fin 3) : reVec v i = RCLike.re (v i) := rfl
@[simp] theorem imVec_apply (v : Vec 𝕜) (i : Fin 3) : imVec v i = RCLike.im (v i) := rfl

theorem reVec_add_imVec (v : Vec 𝕜) :
    embed 𝕜 (reVec v) + (RCLike.I : 𝕜) • embed 𝕜 (imVec v) = v := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, embed_apply, reVec_apply, imVec_apply]
  rw [mul_comm, RCLike.re_add_im]

theorem continuous_reVec : Continuous (reVec (𝕜 := 𝕜)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    RCLike.continuous_re.comp (PiLp.continuous_apply 2 _ i))

theorem continuous_imVec : Continuous (imVec (𝕜 := 𝕜)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    RCLike.continuous_im.comp (PiLp.continuous_apply 2 _ i))

theorem re_inner_embed (u : Space) (v : Vec 𝕜) :
    RCLike.re ⟪embed 𝕜 u, v⟫_𝕜 = ⟪u, reVec v⟫_ℝ := by
  rw [inner_embed, show ⟪u, reVec v⟫_ℝ = dot u (reVec v) from inner_embed u _]
  simp only [dot, map_sum, embed_apply, RCLike.re_ofReal_mul, reVec_apply]

theorem im_inner_embed (u : Space) (v : Vec 𝕜) :
    RCLike.im ⟪embed 𝕜 u, v⟫_𝕜 = ⟪u, imVec v⟫_ℝ := by
  rw [inner_embed, show ⟪u, imVec v⟫_ℝ = dot u (imVec v) from inner_embed u _]
  simp only [dot, map_sum, embed_apply, RCLike.im_ofReal_mul, imVec_apply]

theorem norm_sq_reVec_imVec (v : Vec 𝕜) :
    ‖v‖ ^ 2 = ‖reVec v‖ ^ 2 + ‖imVec v‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.norm_sq_eq_def, reVec_apply, imVec_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, sq, sq]

variable {Z : Sphere → Vec 𝕜}

/-- Both real fields retain the a.e. tangency of the complex field. -/
theorem Tangent.re_im (ht : Tangent Z) :
    Tangent (𝕜 := ℝ) (reVec ∘ Z) ∧ Tangent (𝕜 := ℝ) (imVec ∘ Z) := by
  unfold Tangent at *
  constructor
  · filter_upwards [ht] with z hz
    simp only [Function.comp_apply, embed_real, ← re_inner_embed, hz, map_zero]
  · filter_upwards [ht] with z hz
    simp only [Function.comp_apply, embed_real, ← im_inner_embed, hz, map_zero]

theorem memLp_reVec (hz : MemLp Z 2 σ) : MemLp (reVec ∘ Z) 2 σ := by
  refine hz.mono (continuous_reVec.comp_aestronglyMeasurable hz.1) (.of_forall fun z => ?_)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_reVec_imVec (Z z)]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem memLp_imVec (hz : MemLp Z 2 σ) : MemLp (imVec ∘ Z) 2 σ := by
  refine hz.mono (continuous_imVec.comp_aestronglyMeasurable hz.1) (.of_forall fun z => ?_)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_reVec_imVec (Z z)]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The two real L² energies add to the original energy. -/
theorem lpNorm_sq_reVec_imVec (hz : MemLp Z 2 σ) :
    lpNorm Z 2 σ ^ 2 = lpNorm (reVec ∘ Z) 2 σ ^ 2 + lpNorm (imVec ∘ Z) 2 σ ^ 2 := by
  have hx := memLp_reVec hz
  have hy := memLp_imVec hz
  rw [lpNorm_two_sq_eq_integral hz, lpNorm_two_sq_eq_integral hx, lpNorm_two_sq_eq_integral hy,
    ← integral_add ((memLp_two_iff_integrable_sq_norm hx.1).mp hx)
      ((memLp_two_iff_integrable_sq_norm hy.1).mp hy)]
  exact integral_congr_ae (.of_forall fun z => norm_sq_reVec_imVec (Z z))

/-- The two mixed terms in the projection product have zero real part. -/
theorem kernel_inner_re (m : Sphere × Sphere → ℝ) (p : Sphere × Sphere) (U V : Vec 𝕜) :
    RCLike.re ⟪kernel 𝕜 m p V, U⟫_𝕜 =
      ⟪kernel ℝ m p (reVec V), reVec U⟫_ℝ + ⟪kernel ℝ m p (imVec V), imVec U⟫_ℝ := by
  rw [kernel_inner, RCLike.re_ofReal_mul, RCLike.mul_re, RCLike.conj_re, RCLike.conj_im,
    kernel_inner_real, kernel_inner_real]
  simp only [re_inner_embed, im_inner_embed]
  ring

variable {ρ c C : ℝ} {m : Sphere × Sphere → ℝ}

theorem Admissible.form_re_eq_add (hm : Admissible ρ c C m) (hz : MemLp Z 2 σ) :
    RCLike.re (form (kernel 𝕜 m) Z Z) =
      form (kernel ℝ m) (reVec ∘ Z) (reVec ∘ Z) + form (kernel ℝ m) (imVec ∘ Z) (imVec ∘ Z) := by
  have hx := memLp_reVec hz
  have hy := memLp_imVec hz
  unfold form
  rw [← integral_re (hm.integrable_kernel_inner hz hz),
    ← integral_add (hm.integrable_kernel_inner hx hx) (hm.integrable_kernel_inner hy hy)]
  exact integral_congr_ae (.of_forall fun p => kernel_inner_re m p (Z p.1) (Z p.2))

/-- **Lemma 80.60**. One pair of tangent representatives works for both
the real part of the quadratic form and the squared L² norm. -/
theorem Admissible.split_tangent (hm : Admissible ρ c C m)
    (hz : MemLp Z 2 σ) (ht : Tangent Z) :
    ∃ X Y : Sphere → Space, MemLp X 2 σ ∧ Tangent X ∧ MemLp Y 2 σ ∧ Tangent Y ∧
      RCLike.re (form (kernel 𝕜 m) Z Z) = form (kernel ℝ m) X X + form (kernel ℝ m) Y Y ∧
      lpNorm Z 2 σ ^ 2 = lpNorm X 2 σ ^ 2 + lpNorm Y 2 σ ^ 2 :=
  ⟨reVec ∘ Z, imVec ∘ Z, memLp_reVec hz, ht.re_im.1, memLp_imVec hz, ht.re_im.2,
    hm.form_re_eq_add hz, lpNorm_sq_reVec_imVec hz⟩

theorem Tangent.congr (ht : Tangent Z) {Z' : Sphere → Vec 𝕜} (he : Z =ᵐ[σ] Z') :
    Tangent Z' := by
  unfold Tangent at *
  filter_upwards [ht, he] with z hz he'
  rwa [← he']

/-- The class-level identities, including the a.e. reconstruction by exactly
the same real fields as in the two scalar equalities. -/
theorem Admissible.split_tangentForm (hm : Admissible ρ c C m) (Z : tangentFields 𝕜) :
    ∃ X Y : tangentFields ℝ,
      (∀ᵐ z ∂σ, embed 𝕜 (X.val z) + (RCLike.I : 𝕜) • embed 𝕜 (Y.val z) = Z.val z) ∧
      RCLike.re (hm.tangentForm 𝕜 Z Z) = hm.tangentForm ℝ X X + hm.tangentForm ℝ Y Y ∧
      ‖Z‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by
  have hz := Lp.memLp Z.val
  have ht : Tangent Z.val := Z.property
  have hx := memLp_reVec hz
  have hy := memLp_imVec hz
  let X : tangentFields ℝ := ⟨hx.toLp _, ht.re_im.1.congr hx.coeFn_toLp.symm⟩
  let Y : tangentFields ℝ := ⟨hy.toLp _, ht.re_im.2.congr hy.coeFn_toLp.symm⟩
  have hX : X.val =ᵐ[σ] reVec ∘ Z.val := hx.coeFn_toLp
  have hY : Y.val =ᵐ[σ] imVec ∘ Z.val := hy.coeFn_toLp
  refine ⟨X, Y, ?_, ?_, ?_⟩
  · filter_upwards [hX, hY] with z h1 h2
    rw [h1, h2]
    exact reVec_add_imVec _
  · exact (hm.form_re_eq_add hz).trans (congrArg₂ (· + ·)
      (form_kernel_congr .rfl hX.symm hX.symm) (form_kernel_congr .rfl hY.symm hY.symm))
  · change ‖Z.val‖ ^ 2 = ‖hx.toLp _‖ ^ 2 + ‖hy.toLp _‖ ^ 2
    rw [Lp.norm_def, Lp.norm_toLp, Lp.norm_toLp, toReal_eLpNorm hz.1,
      toReal_eLpNorm hx.1, toReal_eLpNorm hy.1]
    exact lpNorm_sq_reVec_imVec hz

end Curvature.Angular
