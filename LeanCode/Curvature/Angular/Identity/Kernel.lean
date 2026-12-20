import Curvature.Angular.Forms
import Curvature.Angular.Product
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The angular kernel and its absolute convergence

Lemma 80.60 (`st:p1-sphere:identity`), first part. The scalar in the rank-one
operator is real. Consequently the first-linear pairing conjugates only
the projection of the second field. All estimates on the mask are a.e.
-/

open Filter MeasureTheory InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section

namespace Curvature.Angular

variable {𝕜 : Type*} [RCLike 𝕜]

theorem kernel_inner (m : Sphere × Sphere → ℝ) (p : Sphere × Sphere) (U V : Vec 𝕜) :
    ⟪kernel 𝕜 m p V, U⟫_𝕜 = (RCLike.ofReal (-4 * m p / chord p ^ 4) : 𝕜) *
      (⟪embed 𝕜 (diff p), U⟫_𝕜 * conj ⟪embed 𝕜 (diff p), V⟫_𝕜) := by
  rw [kernel, smul_apply, rankOne_apply,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_left, RCLike.conj_ofReal, inner_smul_left,
    mul_comm (conj _)]

theorem kernel_inner_real (m : Sphere × Sphere → ℝ) (p : Sphere × Sphere) (U V : Space) :
    ⟪kernel ℝ m p V, U⟫_ℝ = (-4 * m p / chord p ^ 4) *
      (⟪diff p, U⟫_ℝ * ⟪diff p, V⟫_ℝ) := by
  simpa using kernel_inner m p U V

variable {ρ c C : ℝ} {m n : Sphere × Sphere → ℝ}

/-- The near region has zero kernel. Outside it the two chord factors from
the rank-one norm cancel two powers in the denominator. -/
theorem Admissible.norm_kernel_le (hm : Admissible ρ c C m) (𝕜 : Type*) [RCLike 𝕜] :
    ∀ᵐ p ∂pairMeasure, ‖kernel 𝕜 m p‖ ≤ 4 / (c * ρ) ^ 2 := by
  have hc := mul_pos hm.c_pos hm.rho_pos
  filter_upwards [hm.bounds, hm.near] with p hb hn
  by_cases hd : chord p < c * ρ
  · simp only [kernel, hn hd, mul_zero, zero_div, zero_smul, norm_zero]
    positivity
  have hp := hc.trans_le (le_of_not_gt hd)
  rw [kernel, norm_smul, norm_rankOne, norm_embed, ← sq, Real.norm_eq_abs, abs_div,
    abs_mul, abs_neg, abs_of_nonneg hb.1, abs_of_pos (pow_pos hp _),
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  change 4 * m p / chord p ^ 4 * chord p ^ 2 ≤ _
  calc
    _ = 4 * m p / chord p ^ 2 := by field_simp
    _ ≤ _ := div_le_div₀ (by norm_num) (mul_le_of_le_one_right (by norm_num) hb.2)
      (by positivity) (pow_le_pow_left₀ hc.le (le_of_not_gt hd) _)

variable {X X' Y Y' : Sphere → Vec 𝕜}

/-- A.e. measurability suffices even if the mask itself is only measurable
for the completed product. The chord expression uses total real division. -/
theorem Admissible.aestronglyMeasurable_kernel_inner (hm : Admissible ρ c C m)
    (hX : AEStronglyMeasurable X σ) (hY : AEStronglyMeasurable Y σ) :
    AEStronglyMeasurable (fun p => ⟪kernel 𝕜 m p (Y p.2), X p.1⟫_𝕜) pairMeasure := by
  have hd : AEStronglyMeasurable (fun p => embed 𝕜 (diff p)) pairMeasure :=
    ((continuous_embed 𝕜).comp continuous_diff).aestronglyMeasurable
  have ha : AEMeasurable (fun p => -4 * m p / chord p ^ 4) pairMeasure :=
    (aemeasurable_const.mul hm.measurable.aemeasurable).div
      (continuous_chord.measurable.pow_const 4).aemeasurable
  simp only [kernel_inner]
  exact (RCLike.continuous_ofReal.comp_aestronglyMeasurable ha.aestronglyMeasurable).mul
    ((hd.inner (𝕜 := 𝕜) hX.comp_fst).mul (hd.inner (𝕜 := 𝕜) hY.comp_snd).star)

/-- **Lemma 80.60**, absolute convergence for either order of the fields.
It holds without imposing tangency. -/
theorem Admissible.integrable_kernel_inner (hm : Admissible ρ c C m)
    (hX : MemLp X 2 σ) (hY : MemLp Y 2 σ) :
    Integrable (fun p => ⟪kernel 𝕜 m p (Y p.2), X p.1⟫_𝕜) pairMeasure := by
  have hi := (product_integral hX hY).1.const_mul (4 / (c * ρ) ^ 2)
  refine hi.mono' (hm.aestronglyMeasurable_kernel_inner hX.1 hY.1) ?_
  filter_upwards [hm.norm_kernel_le 𝕜] with p hp
  calc
    _ ≤ ‖kernel 𝕜 m p (Y p.2)‖ * ‖X p.1‖ := norm_inner_le_norm _ _
    _ ≤ 4 / (c * ρ) ^ 2 * ‖Y p.2‖ * ‖X p.1‖ :=
      mul_le_mul_of_nonneg_right ((kernel 𝕜 m p).le_of_opNorm_le hp _) (norm_nonneg _)
    _ = _ := by ring

/-- All three representatives may be changed simultaneously. -/
theorem form_kernel_congr (hm : m =ᵐ[pairMeasure] n) (hX : X =ᵐ[σ] X') (hY : Y =ᵐ[σ] Y') :
    form (kernel 𝕜 m) X Y = form (kernel 𝕜 n) X' Y' := by
  apply integral_congr_ae
  filter_upwards [hm, ae_pair_congr hX hY] with p hp hxy
  rw [Prod.mk.injEq] at hxy
  simp only [kernel, hp, hxy.1, hxy.2]

@[simp] theorem embed_neg (u : Space) : embed 𝕜 (-u) = -embed 𝕜 u := by
  ext i
  simp [PiLp.neg_apply]

/-- Swapping the variables reverses the chord twice. The a.e. symmetry of
the mask gives Hermitian symmetry with the first-linear convention. -/
theorem Admissible.form_conj_symm (hm : Admissible ρ c C m) (X Y : Sphere → Vec 𝕜) :
    conj (form (kernel 𝕜 m) X Y) = form (kernel 𝕜 m) Y X := by
  unfold form pairMeasure
  rw [← integral_conj, ← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards [hm.symm] with p hp
  simp only [kernel_inner, Prod.fst_swap, Prod.snd_swap, diff_swap, chord_swap, embed_neg,
    inner_neg_left, map_mul, map_neg, RCLike.conj_ofReal, RCLike.conj_conj, ← hp]
  ring

end Curvature.Angular
