import Curvature.Atoms.Radial

/-!
# The map `𝒞_κ`

For Lemma `st:fd180-6:transport`. The map `𝒞_κ` is the identity for `κ = 1` and the complex
conjugation for `κ = -1`. On the weighted space 𝒲 it keeps the norm, and the positive radial
transform satisfies `(𝒫(δ𝒞_κ f))(ω,v) = δ 𝒞_κ (𝒫f)(ω,κv)` for real δ.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology ComplexConjugate
noncomputable section

namespace Curvature.LowReference.LabelTransport

open Angular (Space Sphere σ)
open Atoms.Radial (W product reflection_preserving transform)

/-- The map `𝒞_κ` on ℂ: the identity for `κ = 1` and the complex conjugation otherwise. -/
def conjugate (κ : ℝ) (z : ℂ) : ℂ := if κ = 1 then z else conj z

section Numbers

theorem conjugate_one (z : ℂ) : conjugate 1 z = z := if_pos rfl

theorem conjugate_neg_one (z : ℂ) : conjugate (-1) z = conj z := if_neg (by norm_num)

variable (κ : ℝ) (z : ℂ)

theorem conjugate_zero : conjugate κ 0 = 0 := by
  unfold conjugate
  split_ifs
  · rfl
  · exact map_zero _

theorem conjugate_re : (conjugate κ z).re = z.re := by
  unfold conjugate
  split_ifs
  · rfl
  · exact Complex.conj_re z

theorem conjugate_ofReal_mul (r : ℝ) : conjugate κ (r * z) = r * conjugate κ z := by
  unfold conjugate
  split_ifs
  · rfl
  · rw [map_mul,Complex.conj_ofReal]

/-- `i r 𝒞_κ z = κ 𝒞_κ (i r z)` for real r. -/
theorem conjugate_factor {κ : ℝ} (h : κ = -1 ∨ κ = 1) (r : ℝ) (z : ℂ) :
    Complex.I * r * conjugate κ z = κ * conjugate κ (Complex.I * r * z) := by
  rcases h with rfl | rfl
  · simp only [conjugate_neg_one,map_mul,Complex.conj_I,Complex.conj_ofReal]
    push_cast
    ring
  · simp only [conjugate_one,Complex.ofReal_one,one_mul]

theorem measurable_conjugate : Measurable fun z : ℝ × ℂ => conjugate z.1 z.2 :=
  Measurable.ite (measurable_fst (measurableSet_singleton 1)) measurable_snd
    (Complex.continuous_conj.measurable.comp measurable_snd)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}

theorem integral_conjugate : ∫ x, conjugate κ (f x) ∂μ = conjugate κ (∫ x, f x ∂μ) := by
  unfold conjugate
  split_ifs
  · rfl
  · exact integral_conj

theorem integrable_conjugate (h : Integrable f μ) : Integrable (fun x => conjugate κ (f x)) μ := by
  unfold conjugate
  split_ifs
  · exact h
  · exact ((Complex.conjLIE.toContinuousLinearEquiv : ℂ ≃L[ℝ] ℂ).integrable_comp_iff).mpr h

end Numbers

section Classes

/-- The map `𝒞_κ` on the weighted space 𝒲 -/
def conjugateClass (κ : ℝ) (g : W) : W := if κ = 1 then g else star g

theorem conjugateClass_norm (κ : ℝ) (g : W) : ‖conjugateClass κ g‖ = ‖g‖ := by
  unfold conjugateClass
  split_ifs
  · rfl
  · change ‖star g.stored‖ = ‖g.stored‖
    rw [Lp.norm_def,Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae ?_)
    filter_upwards [Lp.coeFn_star g.stored] with ξ hξ
    rw [hξ]
    exact norm_star (g.stored ξ)

theorem conjugateClass_rep (κ : ℝ) (g : W) {F : Space → ℂ} (h : g.rep =ᵐ[volume] F) :
    (conjugateClass κ g).rep =ᵐ[volume] fun ξ => conjugate κ (F ξ) := by
  unfold conjugateClass conjugate
  split_ifs
  · exact h
  · exact g.rep_star.trans (h.mono fun ξ hξ => congrArg conj hξ)

theorem conjugateClass_strong {Γ : Type*} [MeasurableSpace Γ] {κ : Γ → ℝ} (hκ : Measurable κ)
    {f : Γ → W} (hf : StronglyMeasurable f) :
    StronglyMeasurable fun γ => conjugateClass (κ γ) (f γ) := by
  have hs : Continuous (star : W → W) := W.store.symm.continuous.comp
    ((Atoms.FourierScale.continuous_conjugate volume).comp W.store.continuous)
  exact StronglyMeasurable.ite (hκ (measurableSet_singleton 1)) hf (hs.comp_stronglyMeasurable hf)

/-- The radial transform of `δ 𝒞_κ g` -/
theorem transform_conjugateClass {κ : ℝ} (h : κ = -1 ∨ κ = 1) (δ : ℝ) (g : W)
    {G : Sphere × ℝ → ℂ} (hG : transform g =ᵐ[product] G) :
    transform ((δ : ℂ) • conjugateClass κ g) =ᵐ[product]
      fun z => (δ : ℂ) * conjugate κ (G (z.1,κ * z.2)) := by
  rw [map_smul]
  refine (Lp.coeFn_smul (δ : ℂ) (transform (conjugateClass κ g))).trans ?_
  suffices H : transform (conjugateClass κ g) =ᵐ[product]
      fun z => conjugate κ (G (z.1,κ * z.2)) by
    filter_upwards [H] with z hz
    rw [Pi.smul_apply,hz,smul_eq_mul]
  rcases h with rfl | rfl
  · have h₁ : conjugateClass (-1) g = star g := if_neg (by norm_num)
    rw [h₁]
    have h₂ := reflection_preserving.quasiMeasurePreserving.ae (Atoms.Radial.conjugate_ae g)
    have h₃ := reflection_preserving.quasiMeasurePreserving.ae hG
    filter_upwards [h₂,h₃] with z hz hz'
    rw [conjugate_neg_one,neg_one_mul,← hz',← hz,neg_neg]
  · have h₁ : conjugateClass 1 g = g := if_pos rfl
    rw [h₁]
    filter_upwards [hG] with z hz
    rw [conjugate_one,one_mul,hz]

end Classes

end Curvature.LowReference.LabelTransport
