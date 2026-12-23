import Curvature.Measure.Coarea.Temporal
import Curvature.Optical.Lapse.Interpolation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integration background for product slabs

Remark `st:improve1:fixed:background`. Item (5) collects Tonelli, Fubini and the convergence
theorems with their exact measurability hypotheses, and the disintegration of a temporal slab for
nonnegative, real and complex functions. Item (6) contains Hölder, triangle and majorant bounds
for extended seminorms, their real versions, interpolation, and the length factor on a bounded
time interval.
-/

open Filter Manifold MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.ProductSlab.Background

section Integration

variable {X Y Z 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [RCLike 𝕜]
  {μ : Measure X} {ν : Measure Y} {η : Measure Z}

/-- An s-finite measure is a countable sum of finite measures. -/
theorem sfinite_iff : SFinite ν ↔ ∃ m : ℕ → Measure Y, (∀ j, IsFiniteMeasure (m j)) ∧
    ν = Measure.sum m := ⟨fun h => h.out',fun h => ⟨h⟩⟩

/-- Tonelli with the y-integral first, and measurability of the inner integral everywhere. -/
theorem tonelli [SFinite ν] {F : X × Y → ℝ≥0∞} :
    (AEMeasurable F (μ.prod ν) → ∫⁻ z, F z ∂μ.prod ν = ∫⁻ x, ∫⁻ y, F (x,y) ∂ν ∂μ) ∧
    (Measurable F → Measurable fun x => ∫⁻ y, F (x,y) ∂ν) :=
  ⟨fun h => lintegral_prod _ h,fun h => h.lintegral_prod_right'⟩

/-- Fubini for real and complex functions. The slices are integrable almost everywhere and the
inner integral is zero on the other slices. -/
theorem fubini [SFinite μ] [SFinite ν] {F : X × Y → 𝕜} (h : Integrable F (μ.prod ν)) :
    ∫ z, F z ∂μ.prod ν = ∫ x, ∫ y, F (x,y) ∂ν ∂μ ∧
    (∀ᵐ x ∂μ, Integrable (fun y => F (x,y)) ν) ∧
    ∀ x, ¬Integrable (fun y => F (x,y)) ν → ∫ y, F (x,y) ∂ν = 0 :=
  ⟨integral_prod _ h,h.prod_right_ae,fun _ hx => integral_undef hx⟩

theorem dominated {F : ℕ → Z → 𝕜} {G : Z → 𝕜} {b : Z → ℝ}
    (hF : ∀ j, AEStronglyMeasurable (F j) η) (hb : Integrable b η)
    (h : ∀ j, ∀ᵐ z ∂η, ‖F j z‖ ≤ b z) (hl : ∀ᵐ z ∂η, Tendsto (fun j => F j z) atTop (𝓝 (G z))) :
    Tendsto (fun j => ∫ z, F j z ∂η) atTop (𝓝 (∫ z, G z ∂η)) :=
  tendsto_integral_of_dominated_convergence b hF hb h hl

theorem monotone_convergence {F : ℕ → Z → ℝ≥0∞} (hF : ∀ j, Measurable (F j)) (hm : Monotone F) :
    ∫⁻ z, ⨆ j, F j z ∂η = ⨆ j, ∫⁻ z, F j z ∂η := lintegral_iSup hF hm

theorem fatou {F : ℕ → Z → ℝ≥0∞} (hF : ∀ j, Measurable (F j)) :
    ∫⁻ z, liminf (fun j => F j z) atTop ∂η ≤ liminf (fun j => ∫⁻ z, F j z ∂η) atTop :=
  lintegral_liminf_le hF

theorem tendsto_ofReal {r : ℕ → ℝ} {s : ℝ} (h : Tendsto r atTop (𝓝 s)) :
    Tendsto (fun j => ENNReal.ofReal (r j)) atTop (𝓝 (ENNReal.ofReal s)) :=
  ENNReal.tendsto_ofReal h

end Integration

section Temporal

variable {E V H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
  {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M}
  (h : Coarea.TemporalSlab (V := V) I g J t P j) {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] (a : OrthonormalBasis ι ℝ E) (b : OrthonormalBasis κ ℝ V)
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V]
  [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
  [∀ r, SecondCountableTopology (P r)]

/-- Borel slice integrals and the lapse-weighted disintegration for nonnegative functions. -/
theorem temporal_lintegral {f : M → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun r : ℝ => ∫⁻ p, f p ∂h.slice b r) ∧
      ∫⁻ p, f p ∂h.dV a =
        ∫⁻ r in J.carrier, ∫⁻ p, f p * ENNReal.ofReal (lapse I g t p) ∂h.slice b r :=
  ⟨h.measurable_lintegral_slice b hf,h.coarea a b hf⟩

/-- The same identity for bulk integrable complex functions. -/
theorem temporal_complex {f : M → ℂ} (hf : Measurable f) (hi : Integrable f (h.dV a)) :
    ∫ p, f p ∂h.dV a = ∫ r in J.carrier, ∫ p, (lapse I g t p : ℂ) * f p ∂h.slice b r := by
  have hF : Measurable fun p => lapse I g t p • f p := h.lapse_continuous.measurable.smul hf
  rw [(h.coarea_complex a b hf hi).2.2.2.2]
  refine integral_congr_ae (.of_forall fun r => (Coarea.sectionIntegral_eq hF r).trans ?_)
  simp only [Complex.real_smul]

/-- The same identity for bulk integrable real functions. -/
theorem temporal_real {f : M → ℝ} (hf : Measurable f) (hi : Integrable f (h.dV a)) :
    ∫ p, f p ∂h.dV a = ∫ r in J.carrier, ∫ p, lapse I g t p * f p ∂h.slice b r := by
  have H := temporal_complex h a b (Complex.measurable_ofReal.comp hf) hi.ofReal
  simp only [Function.comp_apply,← Complex.ofReal_mul,integral_complex_ofReal] at H
  exact Complex.ofReal_injective H

end Temporal

section Norms

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} {u v w p : ℝ≥0∞}

/-- Hölder for extended seminorms. -/
theorem holder (he : u⁻¹ = v⁻¹ + w⁻¹) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => f x * g x) u μ ≤ eLpNorm f v μ * eLpNorm g w μ := by
  haveI : ENNReal.HolderTriple v w u := (ENNReal.holderTriple_iff v w u).mpr he.symm
  exact eLpNorm_smul_le_mul_eLpNorm (p := v) (q := w) (r := u) (φ := f) (f := g) hg hf

/-- For finite inputs the product is measurable with finite seminorm, and Hölder holds for the
real norms. -/
theorem holder_real (he : u⁻¹ = v⁻¹ + w⁻¹) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (h₁ : eLpNorm f v μ < ⊤) (h₂ : eLpNorm g w μ < ⊤) :
    AEStronglyMeasurable (fun x => f x * g x) μ ∧ eLpNorm (fun x => f x * g x) u μ < ⊤ ∧
      lpNorm (fun x => f x * g x) u μ ≤ lpNorm f v μ * lpNorm g w μ := by
  have hm : AEStronglyMeasurable (fun x => f x * g x) μ := hf.fun_mul hg
  have h := holder he hf hg
  have ht := ENNReal.mul_lt_top h₁ h₂
  refine ⟨hm,h.trans_lt ht,?_⟩
  have hr := ENNReal.toReal_mono ht.ne h
  rw [ENNReal.toReal_mul,toReal_eLpNorm hm,toReal_eLpNorm hf,toReal_eLpNorm hg] at hr
  exact hr

/-- Integral Cauchy–Schwarz, the exponents `(1,2,2)` on absolute values. -/
theorem cauchy_schwarz (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  have h := holder (u := 1) (v := 2) (w := 2)
    (by rw [inv_one,ENNReal.inv_two_add_inv_two]) hf hg
  rw [eLpNorm_one_eq_lintegral_enorm] at h
  simpa only [enorm_mul] using h

theorem triangle (hp : 1 ≤ p) (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f + g) p μ ≤ eLpNorm f p μ + eLpNorm g p μ := eLpNorm_add_le hf hg hp

theorem majorant (h : ∀ᵐ x ∂μ, |f x| ≤ g x) : eLpNorm f p μ ≤ eLpNorm g p μ :=
  eLpNorm_mono_ae_real h

/-- The scalar bounds apply to the measurable Euclidean length of a finite array. -/
theorem array_length {ι : Type*} [Fintype ι] {F : X → EuclideanSpace ℝ ι}
    (hF : ∀ i, AEStronglyMeasurable (fun x => F x i) μ) :
    AEStronglyMeasurable F μ ∧ AEStronglyMeasurable (fun x => ‖F x‖) μ ∧
      eLpNorm (fun x => ‖F x‖) p μ = eLpNorm F p μ := by
  have h : AEStronglyMeasurable F μ := (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
    (aemeasurable_pi_iff.mpr fun i => (hF i).aemeasurable).aestronglyMeasurable
  exact ⟨h,h.norm,eLpNorm_norm _⟩

/-- Interpolation with the weight θ on the first norm, for all exponents. -/
theorem interpolation {z : ℝ≥0∞} {θ : ℝ} (hf : AEStronglyMeasurable f μ)
    (hv : eLpNorm f v μ < ⊤) (hw : eLpNorm f w μ < ⊤) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (he : z⁻¹ = ENNReal.ofReal θ / v + ENNReal.ofReal (1 - θ) / w) :
    eLpNorm f z μ < ⊤ ∧ lpNorm f z μ ≤ lpNorm f v μ ^ θ * lpNorm f w μ ^ (1 - θ) := by
  have h := Optical.Lapse.interpolation (θ := 1 - θ) hf hv hw
    ⟨sub_pos.mpr hθ.2,sub_lt_self _ hθ.1⟩ (by rw [sub_sub_cancel]; exact he.symm)
  rw [sub_sub_cancel] at h
  exact ⟨h.1.2,h.2⟩

end Norms

section Time

variable {a b : ℝ≥0∞} {r s : ℝ} {I : Set ℝ} {h : ℝ → ℝ}

/-- The four kinds of bounded intervals have the same length. -/
theorem interval_volume (hI : I = Icc r s ∨ I = Ioo r s ∨ I = Ico r s ∨ I = Ioc r s) :
    volume.restrict I univ = ENNReal.ofReal (s - r) := by
  rw [Measure.restrict_apply_univ]
  rcases hI with rfl | rfl | rfl | rfl
  exacts [Real.volume_Icc,Real.volume_Ioo,Real.volume_Ico,Real.volume_Ioc]

/-- The norm of the constant one is `S^{1/c}` for finite exponents. -/
theorem constant_norm (hI : I = Icc r s ∨ I = Ioo r s ∨ I = Ico r s ∨ I = Ioc r s) {c : ℝ≥0∞}
    (hc : 1 ≤ c) (ht : c ≠ ⊤) :
    eLpNorm (fun _ : ℝ => (1:ℝ)) c (volume.restrict I) =
      ENNReal.ofReal (s - r) ^ (1 / c.toReal) := by
  rw [eLpNorm_const' _ (zero_lt_one.trans_le hc).ne' ht,interval_volume hI,enorm_one,one_mul]

/-- The length factor `S^{1/a-1/b}` for `a ≤ b`, including `b = ∞`. For `a = b` it is one. -/
theorem time_embedding (hI : I = Icc r s ∨ I = Ioo r s ∨ I = Ico r s ∨ I = Ioc r s)
    (hab : a ≤ b) (hh : AEStronglyMeasurable h (volume.restrict I)) :
    eLpNorm h a (volume.restrict I) ≤
      ENNReal.ofReal (s - r) ^ (1 / a.toReal - 1 / b.toReal) * eLpNorm h b (volume.restrict I) := by
  have H := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hab hh
  rwa [interval_volume hI,mul_comm] at H

/-- The time embedding for real norms, when the right norm is finite. -/
theorem time_embedding_real (hI : I = Icc r s ∨ I = Ioo r s ∨ I = Ico r s ∨ I = Ioc r s)
    (hrs : r < s) (hab : a ≤ b) (hh : AEStronglyMeasurable h (volume.restrict I))
    (hb : eLpNorm h b (volume.restrict I) < ⊤) :
    lpNorm h a (volume.restrict I) ≤
      (s - r) ^ (1 / a.toReal - 1 / b.toReal) * lpNorm h b (volume.restrict I) := by
  have hS : (0:ℝ) < s - r := sub_pos.mpr hrs
  have H := time_embedding hI hab hh
  rw [ENNReal.ofReal_rpow_of_pos hS] at H
  have H' := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb).ne H
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg hS.le _),
    toReal_eLpNorm hh,toReal_eLpNorm hh] at H'

/-- On an interval of zero length all seminorms vanish. -/
theorem zero_length (hI : I = Icc r s ∨ I = Ioo r s ∨ I = Ico r s ∨ I = Ioc r s) (hs : s ≤ r) :
    eLpNorm h a (volume.restrict I) = 0 := by
  have h₀ : volume.restrict I = 0 := Measure.measure_univ_eq_zero.mp
    ((interval_volume hI).trans (ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hs)))
  rw [h₀,eLpNorm_measure_zero]

end Time
end Curvature.ProductSlab.Background
