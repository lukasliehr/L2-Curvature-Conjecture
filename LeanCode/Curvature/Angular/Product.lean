import Curvature.Angular.Sphere
import Curvature.Angular.Schur

/-!
# Product domination on the angular sphere

Lemma 80.59 (`st:fm115-3:product-integral`). The two coefficient spaces are
independent. The estimate uses the constant kernel in Lemma 80.6, whose row
and column integrals are both the unnormalised mass from Lemma 80.58.
-/

open MeasureTheory
open scoped ENNReal

namespace Curvature.Angular

/-- Pullbacks of exceptional sets in either coordinate are product-null.
No measurability assumptions on the changed representatives are needed. -/
theorem ae_pair_congr {E F : Type*} {X X' : Sphere → E} {Y Y' : Sphere → F}
    (hX : X =ᵐ[σ] X') (hY : Y =ᵐ[σ] Y') :
    (fun p : Sphere × Sphere => (X p.1, Y p.2)) =ᵐ[σ.prod σ]
      fun p => (X' p.1, Y' p.2) :=
  (Measure.quasiMeasurePreserving_fst.ae_eq_comp hX).prodMk
    (Measure.quasiMeasurePreserving_snd.ae_eq_comp hY)

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {X : Sphere → E} {Y : Sphere → F}

/-- Every square-integrable representative admits a Borel version. -/
theorem exists_measurable_memLp_two [MeasurableSpace E] [BorelSpace E]
    (hX : MemLp X 2 σ) :
    ∃ X' : Sphere → E, Measurable X' ∧ X =ᵐ[σ] X' ∧ MemLp X' 2 σ :=
  ⟨hX.1.mk X, hX.1.stronglyMeasurable_mk.measurable, hX.1.ae_eq_mk,
    (memLp_congr_ae hX.1.ae_eq_mk).mp hX⟩

/-- **Lemma 80.59** in terms of representatives, including the exact separation
into the two real L¹ norms. -/
theorem product_integral (hX : MemLp X 2 σ) (hY : MemLp Y 2 σ) :
    Integrable (fun p => ‖X p.1‖ * ‖Y p.2‖) (σ.prod σ) ∧
    (∫ p, ‖X p.1‖ * ‖Y p.2‖ ∂σ.prod σ) = lpNorm X 1 σ * lpNorm Y 1 σ ∧
    lpNorm X 1 σ * lpNorm Y 1 σ ≤ 4 * Real.pi * lpNorm X 2 σ * lpNorm Y 2 σ := by
  have mass : (∫⁻ _ : Sphere, ENNReal.ofReal (1 : ℝ) ∂σ) ≤ ENNReal.ofReal (4 * Real.pi) := by
    simp only [ENNReal.ofReal_one, lintegral_const, one_mul, sphere_mass_ennreal, le_refl]
  obtain ⟨hi, hle⟩ := integral_schur (H := fun _ => 1) (M := 4 * Real.pi)
    measurable_const (fun _ => zero_le_one) (by positivity)
    (.of_forall fun _ => mass) (.of_forall fun _ => mass) hX hY
  simp only [one_mul] at hi hle
  have he : (∫ p, ‖X p.1‖ * ‖Y p.2‖ ∂σ.prod σ) = lpNorm X 1 σ * lpNorm Y 1 σ := by
    rw [lpNorm_one_eq_integral_norm hX.1, lpNorm_one_eq_integral_norm hY.1]
    exact integral_prod_mul (fun z => ‖X z‖) (fun w => ‖Y w‖)
  exact ⟨hi, he, he.ge.trans hle⟩

/-- The one-field L¹ estimate, including the zero field. -/
theorem lpNorm_one_le_two (hX : MemLp X 2 σ) :
    lpNorm X 1 σ ≤ Real.sqrt (4 * Real.pi) * lpNorm X 2 σ := by
  apply (sq_le_sq₀ lpNorm_nonneg (mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), sq, sq, ← mul_assoc]
  exact (product_integral hX hX).2.2

/-- Squared L² norm as an integral, for real and complex fields alike. -/
theorem lpNorm_two_sq_eq_integral (hX : MemLp X 2 σ) :
    lpNorm X 2 σ ^ 2 = ∫ z, ‖X z‖ ^ 2 ∂σ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hX.1]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

/-- Class version. The canonical representatives of the two L² classes are
strongly measurable, and `ae_pair_congr` handles any change of versions. -/
theorem product_integral_Lp (X : Lp E 2 σ) (Y : Lp F 2 σ) :
    Integrable (fun p => ‖X p.1‖ * ‖Y p.2‖) (σ.prod σ) ∧
    (∫ p, ‖X p.1‖ * ‖Y p.2‖ ∂σ.prod σ) = (∫ z, ‖X z‖ ∂σ) * (∫ w, ‖Y w‖ ∂σ) ∧
    (∫ z, ‖X z‖ ∂σ) * (∫ w, ‖Y w‖ ∂σ) ≤ 4 * Real.pi * ‖X‖ * ‖Y‖ := by
  have h := product_integral (Lp.memLp X) (Lp.memLp Y)
  rw [lpNorm_one_eq_integral_norm (Lp.memLp X).1, lpNorm_one_eq_integral_norm (Lp.memLp Y).1,
    ← toReal_eLpNorm (Lp.memLp X).1, ← toReal_eLpNorm (Lp.memLp Y).1,
    ← Lp.norm_def, ← Lp.norm_def] at h
  exact h

end Curvature.Angular
