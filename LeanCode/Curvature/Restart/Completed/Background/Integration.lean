import Curvature.Fourier.ProductL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Holder

/-!
# Integration background of the completed wave section

Items 1 and 7 of `st:restart:completed-wave:background`. Hölder's inequality is stated both for
extended seminorms and for the norms of the classes. The two iterated integrals need s-finite
factors only. The time intervals can be empty or singletons.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Restart.Completed.Background

section Spaces

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem complete_classes (B : Type*) [NormedAddCommGroup B] [CompleteSpace B] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : CompleteSpace (Lp B p μ) := inferInstance

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p q r : ℝ≥0∞}
    {f : X → 𝕜} {g : X → E}

theorem holder_extended (h : p⁻¹ = q⁻¹ + r⁻¹) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => f x • g x) p μ ≤ eLpNorm f q μ * eLpNorm g r μ :=
  haveI : ENNReal.HolderTriple q r p := ⟨h.symm⟩
  eLpNorm_smul_le_mul_eLpNorm hg hf

theorem holder_mem (h : p⁻¹ = q⁻¹ + r⁻¹) (hf : MemLp f q μ) (hg : MemLp g r μ) :
    MemLp (fun x => f x • g x) p μ :=
  haveI : ENNReal.HolderTriple q r p := ⟨h.symm⟩
  hg.smul hf

theorem holder_norm (h : p⁻¹ = q⁻¹ + r⁻¹) (hf : MemLp f q μ) (hg : MemLp g r μ) :
    ‖(holder_mem h hf hg).toLp _‖ ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  rw [Lp.norm_toLp,Lp.norm_toLp,Lp.norm_toLp,← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.2.ne hg.2.ne) (holder_extended h hf.1 hg.1)

end Spaces

section Iterated

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

theorem sfinite_of_sigmaFinite [SigmaFinite μ] : SFinite μ := inferInstance

theorem tonelli [SFinite ν] {h : X × Y → ℝ≥0∞} (hh : AEMeasurable h (μ.prod ν)) :
    ∫⁻ z, h z ∂μ.prod ν = ∫⁻ x, ∫⁻ y, h (x,y) ∂ν ∂μ := lintegral_prod h hh

theorem tonelli_symm [SFinite μ] [SFinite ν] {h : X × Y → ℝ≥0∞}
    (hh : AEMeasurable h (μ.prod ν)) :
    ∫⁻ z, h z ∂μ.prod ν = ∫⁻ y, ∫⁻ x, h (x,y) ∂μ ∂ν := lintegral_prod_symm h hh

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {G : X × Y → B}

theorem fubini [SFinite μ] [SFinite ν] (hG : Integrable G (μ.prod ν)) :
    ∫ z, G z ∂μ.prod ν = ∫ x, ∫ y, G (x,y) ∂ν ∂μ := integral_prod G hG

theorem fubini_symm [SFinite μ] [SFinite ν] (hG : Integrable G (μ.prod ν)) :
    ∫ z, G z ∂μ.prod ν = ∫ y, ∫ x, G (x,y) ∂μ ∂ν := integral_prod_symm G hG

end Iterated

section Limits

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem dominated {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {F : ℕ → X → B} {f : X → B} {b : X → ℝ} (hF : ∀ n, AEStronglyMeasurable (F n) μ)
    (hb : Integrable b μ) (h : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ b x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
  tendsto_integral_of_dominated_convergence b hF hb h ht

theorem fatou {h : ℕ → X → ℝ≥0∞} (hh : ∀ n, AEMeasurable (h n) μ) :
    ∫⁻ x, liminf (fun n => h n x) atTop ∂μ ≤ liminf (fun n => ∫⁻ x, h n x ∂μ) atTop :=
  lintegral_liminf_le' hh

theorem monotone_limit {h : ℕ → X → ℝ≥0∞} (hh : ∀ n, AEMeasurable (h n) μ)
    (hm : ∀ᵐ x ∂μ, Monotone fun n => h n x) :
    ∫⁻ x, ⨆ n, h n x ∂μ = ⨆ n, ∫⁻ x, h n x ∂μ := lintegral_iSup' hh hm

end Limits

section Slices

local notation "vol" d => (volume : Measure (EuclideanSpace ℝ (Fin d)))

variable (𝕜 : Type*) [RCLike 𝕜] (E : Type*) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E]

/-- The scalar slice space is separable. -/
theorem separable_slices (d : ℕ) : SeparableSpace (Lp ℝ 2 (vol d)) :=
  (Fourier.separable_euclidean_L2 d ℝ).1

/-- Joint square integrable classes over a time interval are square integrable maps into the
slice space, with the same norm. The class of a function goes to its slices. -/
theorem interval_slices (I : Set ℝ) (d : ℕ) :
    ∃ Φ : Lp E 2 ((volume.restrict I).prod (vol d)) ≃ₗᵢ[𝕜]
        Lp (Lp E 2 (vol d)) 2 (volume.restrict I),
      ∀ f, ∀ hf : MemLp f 2 ((volume.restrict I).prod (vol d)),
        ⇑(Φ (hf.toLp f)) =ᵐ[volume.restrict I] Fourier.ProductL2.slice (vol d) f := by
  letI := separable_slices d
  letI := FiniteDimensional.proper_rclike 𝕜 E
  exact ⟨Fourier.ProductL2.equiv 𝕜 _ _,fun f hf => Fourier.ProductL2.equiv_toLp 𝕜 hf⟩

omit [RCLike 𝕜] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] in
theorem class_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} (F : Lp E 2 μ) :
    ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂μ := by
  rw [Lp.norm_def,(Lp.memLp F).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat]
  simp_rw [Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity)]
  simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
    (x := ∫ x, ‖F x‖ ^ 2 ∂μ) (n := 2) (by positivity) (by decide)

include 𝕜 in
/-- The square norms of the slices integrate to the square norm on the product. -/
theorem slice_norm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} [SFinite ν] [SeparableSpace (Lp ℝ 2 ν)] {f : X × Y → E}
    (hf : MemLp f 2 (μ.prod ν)) :
    ∫ x, ‖Fourier.ProductL2.slice ν f x‖ ^ 2 ∂μ = ∫ z, ‖f z‖ ^ 2 ∂μ.prod ν := by
  letI := FiniteDimensional.proper_rclike 𝕜 E
  rw [← Fourier.ProductL2.norm_sq 𝕜 hf]
  rw [class_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [Fourier.ProductL2.equiv_toLp 𝕜 hf] with x hx
  rw [hx]

omit [RCLike 𝕜] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] in
/-- Both spaces are zero for an empty interval or a point. -/
theorem interval_null {I : Set ℝ} (hI : volume I = 0) (d : ℕ) :
    Subsingleton (Lp E 2 ((volume.restrict I).prod (vol d))) ∧
      Subsingleton (Lp (Lp E 2 (vol d)) 2 (volume.restrict I)) := by
  have h : volume.restrict I = 0 := Measure.restrict_eq_zero.mpr hI
  rw [h,Measure.zero_prod]
  constructor <;>
  · refine ⟨fun f g => Lp.ext ?_⟩
    rw [ae_zero]
    exact Filter.eventually_bot

theorem interval_null_cases {I : Set ℝ} (h : I = ∅ ∨ ∃ a, I = {a}) : volume I = 0 := by
  rcases h with rfl | ⟨a,rfl⟩ <;> simp

end Slices

end Curvature.Restart.Completed.Background
