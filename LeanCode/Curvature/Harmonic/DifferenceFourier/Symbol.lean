import Curvature.Harmonic.Localization.Delta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Holder

/-!
# Multipliers of whole-space coordinate differences

For `sc:harmonic:ricci-flat-smooth`, step 1, use density to pass the
translation formula to arbitrary square-integrable representatives.
All powers below use the same coordinate, step and Fourier convention.
-/

open Filter MeasureTheory FourierTransform
open scoped ENNReal Real SchwartzMap Topology
noncomputable section

namespace Curvature.RicciCoordinates.Difference
open Sobolev

/-- Translation in physical space is multiplication by a unit-modulus
kernel on the Fourier side. -/
theorem fourier_translate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (a : X 3) (g : L2Class 3 E) :
    (𝓕 (Lp.compMeasurePreserving _ (measurePreserving_add_right volume a) g) :
      L2Class 3 E) =ᵐ[volume] (fun ξ => kernel (2 * π) a ξ • (𝓕 g : L2Class 3 E) ξ) := by
  let T := Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_right volume a)
    (p := 2) (E := E)
  have hc : Continuous (kernel (2 * π) a) := by unfold kernel; fun_prop
  have hm := memLp_top_of_bound (μ := volume) hc.aestronglyMeasurable 1
    (.of_forall fun ξ => (norm_kernel _ _ ξ).le)
  let M := (ContinuousLinearMap.lsmul ℂ (E := E) ℂ).holderL volume ⊤ 2 2 (hm.toLp _)
  have hM (f : L2Class 3 E) : (M f : X 3 → E) =ᵐ[volume]
      (fun ξ => kernel (2 * π) a ξ • f ξ) := by
    have h := (ContinuousLinearMap.lsmul ℂ (E := E) ℂ).coeFn_holder
      (r := 2) (hm.toLp _) f
    filter_upwards [h, hm.coeFn_toLp] with ξ hξ hξ'
    exact hξ.trans (by rw [hξ', ContinuousLinearMap.lsmul_apply])
  let U := (Lp.fourierTransformₗᵢ (X 3) E).toContinuousLinearEquiv.toContinuousLinearMap
  have he : U ∘L T.toContinuousLinearMap = M ∘L U := by
    apply fourier_extension_unique
    intro φ
    let f := φ.toLp 2 volume
    have hi : Integrable (f : X 3 → E) := φ.integrable.congr (φ.coeFn_toLp 2).symm
    have hT : (T f : X 3 → E) =ᵐ[volume] ((f : X 3 → E) ∘ (· + a)) :=
      Lp.coeFn_compMeasurePreserving _ _
    have hi' := (hi.comp_add_right a).congr hT.symm
    apply Lp.ext
    apply (fourier_class_eq_ae (T f) hi').trans
    apply EventuallyEq.trans _ (hM (𝓕 f)).symm
    filter_upwards [fourier_class_eq_ae f hi] with ξ hξ
    rw [hξ, Real.fourier_congr_ae hT]
    have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
      volume (innerₗ (X 3)) (f : X 3 → E) a) ξ
    simpa only [Circle.smul_def, Real.fourierChar_apply] using! h
  have hu : 𝓕 (T g) = M (𝓕 g) := DFunLike.congr_fun he g
  exact hu.symm ▸ hM (𝓕 g)

/-- The factor for one derivative in the coordinate direction. -/
def derivSymbol (e : Fin 3) (ξ : X 3) : ℂ :=
  Complex.I * ↑(2 * π * ξ e)

/-- The forward difference multiplier. -/
def diffSymbol (e : Fin 3) (h : ℝ) (ξ : X 3) : ℂ :=
  h⁻¹ • (Complex.exp (Complex.I * ↑(2 * π * ξ e * h)) - 1)

theorem norm_derivSymbol (e : Fin 3) (ξ : X 3) :
    ‖derivSymbol e ξ‖ = ‖2 * π * ξ e‖ := by
  rw [derivSymbol, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]

theorem norm_derivSymbol_le (e : Fin 3) (ξ : X 3) :
    ‖derivSymbol e ξ‖ ≤ weight ξ := by
  apply le_of_sq_le_sq _ (weight_pos ξ).le
  rw [norm_derivSymbol, Real.norm_eq_abs, sq_abs, weight_sq_coordinates]
  exact (Finset.single_le_sum (f := fun a => (2 * π * ξ a) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ e)).trans (le_add_of_nonneg_left zero_le_one)

theorem norm_diffSymbol_le (e : Fin 3) (h : ℝ) (ξ : X 3) :
    ‖diffSymbol e h ξ‖ ≤ ‖derivSymbol e ξ‖ := by
  by_cases hh : h = 0
  · simp [hh, diffSymbol]
  rw [diffSymbol, norm_smul, norm_inv, norm_derivSymbol]
  refine (mul_le_mul_of_nonneg_left Real.norm_exp_I_mul_ofReal_sub_one_le
    (by positivity)).trans ?_
  rw [norm_mul, mul_comm _ ‖h‖, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hh)]

theorem tendsto_diffSymbol (e : Fin 3) (ξ : X 3) :
    Tendsto (fun h => diffSymbol e h ξ) (𝓝[>] (0:ℝ)) (𝓝 (derivSymbol e ξ)) := by
  have hd : HasDerivAt (fun h : ℝ => Complex.exp (Complex.I * ↑(2 * π * ξ e * h)))
      (derivSymbol e ξ) 0 := by
    simpa [derivSymbol] using
      (((((hasDerivAt_id' (0:ℝ)).const_mul (2 * π * ξ e)).ofReal_comp).const_mul
        Complex.I).cexp)
  have ht := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE 0)
  apply ht.congr'
  exact .of_forall fun h => by simp [slope_def_module, diffSymbol]

variable {f g : Scalar}

/-- Use a single choice of L² Fourier representative for a given scalar. -/
def scalarFourier (hf : MemLp f 2 volume) : L2Class 3 (Complexified ℝ) :=
  𝓕 (embedL2 (hf.toLp f))

theorem norm_scalarFourier (hf : MemLp f 2 volume) :
    ‖scalarFourier hf‖ = (eLpNorm f 2 volume).toReal := by
  rw [scalarFourier, Lp.norm_fourier_eq, norm_embedL2, Lp.norm_toLp]

theorem scalarFourier_deriv (e : Fin 3) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hd : HasWeakDeriv volume ⊤ [axis e] f g) :
    (scalarFourier hg : X 3 → Complexified ℝ) =ᵐ[volume]
      (fun ξ => derivSymbol e ξ • scalarFourier hf ξ) := by
  have he := (real_weak_coordinate_fourier e (hf.toLp f) (hg.toLp g)).mp
    (hd.congr (ae_restrict_of_ae hf.coeFn_toLp.symm) (ae_restrict_of_ae hg.coeFn_toLp.symm))
  apply he.trans
  filter_upwards with ξ
  rw [← Complex.coe_smul, smul_smul, derivSymbol, scalarFourier]
  congr 1
  push_cast
  ring

private theorem embed_translate (hf : MemLp f 2 volume) (a : X 3) :
    embedL2 ((hf.comp_measurePreserving (measurePreserving_add_right volume a)).toLp _) =
      Lp.compMeasurePreserving _ (measurePreserving_add_right volume a)
        (embedL2 (hf.toLp _)) := by
  let ht := measurePreserving_add_right volume a
  let hg := hf.comp_measurePreserving ht
  apply Lp.ext
  filter_upwards [embedL2_ae (hg.toLp _), hg.coeFn_toLp,
    Lp.coeFn_compMeasurePreserving (embedL2 (hf.toLp _)) ht,
    ht.quasiMeasurePreserving.ae_eq_comp (embedL2_ae (hf.toLp _)),
    ht.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, h₄]
  exact congrArg Complexified.embed h₅.symm

theorem scalarFourier_translate (hf : MemLp f 2 volume) (a : X 3) :
    (scalarFourier (hf.comp_measurePreserving (measurePreserving_add_right volume a)) :
      X 3 → Complexified ℝ) =ᵐ[volume]
        (fun ξ => kernel (2 * π) a ξ • scalarFourier hf ξ) := by
  rw [scalarFourier, embed_translate hf a]
  exact fourier_translate _ _

theorem scalarFourier_diff (e : Fin 3) (h : ℝ) (hf : MemLp f 2 volume)
    (hd : MemLp (diff e h f) 2 volume) :
    (scalarFourier hd : X 3 → Complexified ℝ) =ᵐ[volume]
      (fun ξ => diffSymbol e h ξ • scalarFourier hf ξ) := by
  let a := h • axis e
  let ht := hf.comp_measurePreserving (measurePreserving_add_right volume a)
  let u := embedL2 (hf.toLp f)
  let v := embedL2 (ht.toLp _)
  have he : embedL2 (hd.toLp _) = (↑(h⁻¹) : ℂ) • (v - u) := by
    change embedL2 (((ht.sub hf).const_smul h⁻¹).toLp _) = _
    rw [MemLp.toLp_const_smul _ (ht.sub hf), MemLp.toLp_sub ht hf, map_smul, map_sub,
      Complex.coe_smul]
    rfl
  have hw : scalarFourier hd = (↑(h⁻¹) : ℂ) • (𝓕 v - 𝓕 u) := by
    rw [scalarFourier, he, fourier_smul]
    exact congrArg _ ((Lp.fourierTransformₗᵢ _ _).map_sub _ _)
  rw [hw]
  filter_upwards [Lp.coeFn_smul (↑(h⁻¹) : ℂ) (𝓕 v - 𝓕 u), Lp.coeFn_sub (𝓕 v) (𝓕 u),
    scalarFourier_translate hf a] with ξ h₁ h₂ h₃
  have ha : kernel (2 * π) a ξ = Complex.exp (Complex.I * ↑(2 * π * ξ e * h)) := by
    rw [kernel, real_inner_smul_left, axis, EuclideanSpace.inner_single_left]
    simp only [map_one, one_mul]
    congr 1
    rw [mul_comm _ Complex.I, show 2 * π * (h * ξ e) = 2 * π * ξ e * h by ring]
  change ((↑(h⁻¹) : ℂ) • (𝓕 v - 𝓕 u) : L2Class 3 (Complexified ℝ)) ξ = _
  change (𝓕 v : L2Class 3 (Complexified ℝ)) ξ =
    kernel (2 * π) a ξ • (𝓕 u : L2Class 3 (Complexified ℝ)) ξ at h₃
  rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, ha, diffSymbol, smul_assoc, sub_smul,
    one_smul, Complex.coe_smul]
  rfl

theorem scalarFourier_delta (hf : MemLp f 2 volume) (e : Fin 3) (h : ℝ) (j : ℕ) :
    (scalarFourier (memLp_delta hf e h j) : X 3 → Complexified ℝ) =ᵐ[volume]
      (fun ξ => diffSymbol e h ξ ^ j • scalarFourier hf ξ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    suffices ∀ hd : MemLp (delta e h (j+1) f) 2 volume,
        (scalarFourier hd : X 3 → Complexified ℝ) =ᵐ[volume]
          (fun ξ => diffSymbol e h ξ ^ (j+1) • scalarFourier hf ξ) from
      this (memLp_delta hf e h (j+1))
    rw [delta_succ]
    intro hd
    apply (scalarFourier_diff e h (memLp_delta hf e h j) hd).trans
    filter_upwards [ih] with ξ hξ
    rw [hξ, pow_succ', mul_smul]

end Curvature.RicciCoordinates.Difference
