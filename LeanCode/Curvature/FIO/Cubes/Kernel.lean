import Curvature.Initial.Bounds.Integral
import Curvature.Initial.PhaseExponential

/-!
# Compactly weighted phase integrals

For Lemma 26.5 (`fio:cubes`) expand a square on the frequency
product space. The spatial weight and the two absolute frequency
inputs give an integrable majorant before the order is interchanged.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real RealInnerProductSpace ContDiff Topology ComplexConjugate
noncomputable section

namespace Curvature.FIO.Cubes

open Initial.Bounds (D)
open Initial.Differentiate (normalization)
open Initial.PhaseExponential (e)
open Fourier.Normalization (representative)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {Φ : X → X → ℝ} {χ : X → ℝ}
    (hΦ : Measurable (Function.uncurry Φ)) (hχ : Continuous χ)
    (hk : HasCompactSupport χ)

def phase (Φ : X → X → ℝ) (f : D) (x : X) :=
  normalization • ∫ ξ, e (Φ x ξ) * f.val ξ

def kernel (Φ : X → X → ℝ) (χ : X → ℝ) (ξ ζ : X) :=
  (normalization : ℂ)^2 * ∫ x, (χ x : ℂ) * e (Φ x ξ - Φ x ζ)

private def triple (Φ : X → X → ℝ) (χ : X → ℝ) (f : D) (x : X) (p : X × X) :=
  (normalization : ℂ)^2 * ((χ x : ℂ) * e (Φ x p.1 - Φ x p.2)) *
    f.val p.1 * star (f.val p.2)

theorem e_norm (t : ℝ) : ‖e t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem e_sub (s t : ℝ) : e (s-t) = e s * star (e t) := by
  change e (s-t) = e s * conj (e t)
  rw [e,e,e,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    ← Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

theorem e_measurable : Measurable e :=
  (continuous_iff_continuousAt.mpr fun t =>
    (Initial.PhaseExponential.derivative t).continuousAt).measurable

include hΦ in
theorem phase_integrable (f : D) (x : X) : Integrable (fun ξ => e (Φ x ξ) * f.val ξ) := by
  have hm : Measurable (Φ x) := hΦ.comp (measurable_const.prodMk measurable_id)
  exact (Initial.Bounds.integrable f).norm.mono'
    (((e_measurable.comp hm).mul (Lp.stronglyMeasurable f.val).measurable).aestronglyMeasurable)
    (.of_forall fun ξ => by rw [norm_mul,e_norm,one_mul])

include hΦ hχ hk in
private theorem triple_integrable (f : D) :
    Integrable (Function.uncurry (triple Φ χ f)) (volume.prod volume) := by
  have hf := (Initial.Bounds.integrable f).norm
  have hs : Integrable (fun x => ‖(normalization:ℂ)^2‖ * ‖χ x‖) :=
    (hχ.integrable_of_hasCompactSupport hk).norm.const_mul _
  have hm : Measurable (Function.uncurry (triple Φ χ f)) := by
    have hu : Measurable (fun z : X × X × X => Φ z.1 z.2.1) :=
      hΦ.comp (measurable_fst.prodMk measurable_snd.fst)
    have hv : Measurable (fun z : X × X × X => Φ z.1 z.2.2) :=
      hΦ.comp (measurable_fst.prodMk measurable_snd.snd)
    have hd := (Lp.stronglyMeasurable f.val).measurable
    exact ((measurable_const.mul
      ((Complex.measurable_ofReal.comp (hχ.measurable.comp measurable_fst)).mul
        (e_measurable.comp (hu.sub hv)))).mul
          (hd.comp measurable_snd.fst)).mul (continuous_star.measurable.comp (hd.comp measurable_snd.snd))
  have hi : Integrable (fun p : X × X => ‖f.val p.1‖ * ‖f.val p.2‖) := by
    rw [Measure.volume_eq_prod]
    exact hf.mul_prod hf
  refine (hs.mul_prod hi).mono' hm.aestronglyMeasurable (.of_forall fun z => ?_)
  simp only [Function.uncurry,triple,norm_mul,Complex.norm_real,e_norm,norm_star,
    one_mul,mul_assoc,le_refl]

private theorem frequency_integral (Φ : X → X → ℝ) (χ : X → ℝ) (f : D) (x : X) :
    (∫ p : X × X, triple Φ χ f x p) =
      (χ x : ℂ) * (phase Φ f x * star (phase Φ f x)) := by
  let u := fun ξ => e (Φ x ξ) * f.val ξ
  have he (p : X × X) : triple Φ χ f x p =
      ((normalization : ℂ)^2 * (χ x : ℂ)) * (u p.1 * conj (u p.2)) := by
    unfold triple u
    rw [e_sub,map_mul]
    change _ = _ * (_ * (star _ * star _))
    ring
  simp_rw [he]
  rw [integral_const_mul,Measure.volume_eq_prod,
    integral_prod_mul u (fun ζ => conj (u ζ)),integral_conj]
  change _ = (χ x : ℂ) * ((normalization • (∫ ξ, u ξ)) * conj (normalization • (∫ ξ, u ξ)))
  rw [Complex.real_smul,map_mul,Complex.conj_ofReal]
  ring

private theorem spatial_integral (Φ : X → X → ℝ) (χ : X → ℝ) (f : D) (p : X × X) :
    (∫ x, triple Φ χ f x p) = kernel Φ χ p.1 p.2 * f.val p.1 * star (f.val p.2) := by
  unfold triple kernel
  rw [integral_mul_const,integral_mul_const,integral_const_mul]

include hΦ hχ hk in
theorem kernel_formula (f : D) :
    Integrable (fun p : X × X => kernel Φ χ p.1 p.2 * f.val p.1 * star (f.val p.2)) ∧
    (∫ x, (χ x : ℂ) * (phase Φ f x * star (phase Φ f x))) =
      ∫ p : X × X, kernel Φ χ p.1 p.2 * f.val p.1 * star (f.val p.2) := by
  have hi := triple_integrable hΦ hχ hk f
  simp_rw [← spatial_integral,← frequency_integral]
  exact ⟨hi.integral_prod_right,integral_integral_swap hi⟩

end Curvature.FIO.Cubes
