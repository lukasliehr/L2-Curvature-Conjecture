import Curvature.Initial.Bounds.Frequency
import Curvature.Initial.Inversion.Integrals.Operators

/-!
# Borel phase operators into finite-dimensional targets

Definition 66.1(5), `st:initial-bounds:setting`. This includes the scalar
target and all complex Euclidean spaces, including dimension zero.
Absolute convergence is pointwise in space. No output L² estimate
is used in constructing the integral or the linear map.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Bounds
open Angular (Sphere)
open Inversion (X Seed)
open Differentiate (unit unit_apply unit_measurable normalization)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

structure Bounded (b : X × Sphere → E) : Prop where
  measurable : Measurable b
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖b z‖ ≤ C

def kernel (v : Seed) (b : X × Sphere → E) (f : X → ℂ) (x ξ : X) : E :=
  if ξ = 0 then 0 else
    (Complex.exp (Complex.I * (‖ξ‖:ℂ) * (v (x,unit ξ) : ℂ)) * f ξ) • b (x,unit ξ)

def integral (v : Seed) (b : X × Sphere → E) (f : X → ℂ) (x : X) :=
  normalization • ∫ ξ, kernel v b f x ξ

variable {b : X × Sphere → E} {v : Seed}

theorem joint (hv : Measurable v) (hb : Bounded b) {f : X → ℂ} (hf : Measurable f) :
    Measurable (fun z : X × X => kernel v b f z.1 z.2) := by
  have hw : Measurable (fun z : X × X => (z.1,unit z.2)) :=
    measurable_fst.prodMk (unit_measurable.comp measurable_snd)
  have h₁ : Measurable (fun z : X × X => (‖z.2‖ : ℂ)) :=
    Complex.measurable_ofReal.comp measurable_snd.norm
  have h₂ := Complex.measurable_ofReal.comp (hv.comp hw)
  exact Measurable.ite ((measurableSet_singleton (0:X)).preimage measurable_snd) measurable_const
    ((((measurable_const.mul h₁).mul h₂).cexp.mul (hf.comp measurable_snd)).smul
      (hb.measurable.comp hw))

theorem section_integrable (hv : Measurable v) (hb : Bounded b) (h : D) (x : X) :
    Integrable (kernel v b h.val x) volume := by
  obtain ⟨C,hC,he⟩ := hb.bound
  have hm : Measurable (kernel v b h.val x) :=
    (joint hv hb (Lp.stronglyMeasurable h.val).measurable).comp
      (measurable_const.prodMk measurable_id)
  refine ((integrable h).norm.mul_const C).mono' hm.aestronglyMeasurable (.of_forall fun ξ => ?_)
  by_cases hz : ξ = 0
  · rw [kernel,if_pos hz,norm_zero]
    exact mul_nonneg (norm_nonneg _) hC
  rw [kernel,if_neg hz,norm_smul,norm_mul,mul_assoc Complex.I,← Complex.ofReal_mul,
    Complex.norm_exp_I_mul_ofReal,one_mul]
  exact mul_le_mul_of_nonneg_left (he _) (norm_nonneg _)

theorem borel (hv : Measurable v) (hb : Bounded b) {f : X → ℂ} (hf : Measurable f) :
    Measurable (integral v b f) :=
  measurable_const.smul (joint hv hb hf).stronglyMeasurable.integral_prod_right'.measurable

theorem representative (hv : Measurable v) (hb : Bounded b) (h : D)
    {f : X → ℂ} (hf : f =ᵐ[volume] h.val) :
    (∀ x, Integrable (kernel v b f x) volume) ∧ integral v b f = integral v b h.val := by
  have he (x : X) : kernel v b f x =ᵐ[volume] kernel v b h.val x := by
    filter_upwards [hf] with ξ hξ
    simp only [kernel,hξ]
  exact ⟨fun x => (section_integrable hv hb h x).congr (he x).symm,
    funext fun x => congrArg (normalization • ·) (integral_congr_ae (he x))⟩

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
theorem prefactor (v : Seed) (b : X × Sphere → E) (f : X → ℂ) (x : X) :
    (∫ ξ, kernel v b f x ξ) = (2 * π)^((3:ℝ)/2) • integral v b f x := by
  rw [integral,smul_smul,normalization,← Real.rpow_add (by positivity),
    show (3:ℝ)/2 + -3/2 = 0 by ring,Real.rpow_zero,one_smul]

def operator (hv : Measurable v) (hb : Bounded b) : D →ₗ[ℂ] (X → E) where
  toFun h := integral v b h.val
  map_add' h k := by
    funext x
    change normalization • (∫ ξ, kernel v b (h+k).val x ξ) =
      normalization • (∫ ξ, kernel v b h.val x ξ) + normalization • (∫ ξ, kernel v b k.val x ξ)
    rw [← smul_add,← integral_add (section_integrable hv hb _ _) (section_integrable hv hb _ _)]
    apply congrArg (normalization • ·)
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add h.val k.val] with ξ he
    change (h+k).val ξ = _ at he
    by_cases hξ : ξ = 0 <;>
      simp only [kernel,hξ,he,Pi.add_apply,if_true,if_false,mul_add,add_smul,add_zero]
  map_smul' c h := by
    funext x
    change normalization • (∫ ξ, kernel v b (c • h).val x ξ) =
      c • normalization • (∫ ξ, kernel v b h.val x ξ)
    rw [smul_comm c normalization,← integral_smul c]
    apply congrArg (normalization • ·)
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c h.val] with ξ he
    change (c • h).val ξ = _ at he
    by_cases hξ : ξ = 0
    · simp [kernel,hξ]
    simp only [kernel,if_neg hξ,he,Pi.smul_apply,smul_eq_mul,smul_smul,mul_left_comm]

theorem scalar (v : Seed) (b : Inversion.Amplitude) (f : X → ℂ) :
    integral v b f = Differentiate.T v b f := by
  funext x
  apply congrArg (normalization • ·)
  apply integral_congr_ae
  exact .of_forall fun ξ => by simp [kernel,Differentiate.integrand,mul_right_comm]

theorem inverse {v : Seed} (h : D) {x : X} (hx : ∀ w : Sphere, v (x,w) = ⟪x,w.val⟫) :
    integral v (fun _ => (1:ℂ)) h.val x = Fourier.Normalization.representative 1 (⇑h.val) x := by
  rw [scalar,Differentiate.T,Differentiate.normalization,
    Fourier.Normalization.representative_apply,Nat.cast_ofNat]
  apply congrArg ((2*π)^(-(3:ℝ)/2) • ·)
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne (volume : Measure X) 0] with ξ hz
  rw [Differentiate.integrand,if_neg hz,hx,unit_apply hz,real_inner_smul_right,
    mul_one,one_mul,smul_eq_mul,mul_assoc Complex.I,← Complex.ofReal_mul,
    mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hz),mul_comm Complex.I]

theorem flat (h : D) :
    ⇑(FIO.frequency.symm h.val) =ᵐ[volume] integral Inversion.flat (fun _ => (1:ℂ)) h.val := by
  have he := (Coercivity.scalar_integrals (integrable h) (Lp.memLp h.val)).2.2
  rw [Lp.toLp_coeFn] at he
  exact he.trans (.of_eq (funext fun x => (inverse h (v := Inversion.flat)
    (x := x) (fun _ => rfl)).symm))

end Curvature.Initial.Bounds
