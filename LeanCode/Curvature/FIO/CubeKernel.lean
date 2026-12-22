import Curvature.FIO.CubeKernel.Basic
import Curvature.FIO.CubeKernel.Weight

/-!
# Schur bounds and the cost of translating a cube

Lemma `fio:cubes`. The two estimates hold for arbitrary scalar
L² inputs. There is no symmetry assumption on the kernel or its
translation-invariant majorant. The second estimate applies to
the distance-weighted error in the overlap probability.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.FIO.CubeKernel

variable {G : X → X → ℂ} {H : X → ℝ}

theorem dominated (hn : ∀ v, 0 ≤ H v) (hb : ∀ ξ ζ, ‖G ξ ζ‖ ≤ H (ξ-ζ))
    (f : Scalar) (p : X × X) : ‖integrand G f p‖ ≤ majorant H f p := by
  rw [norm_integrand]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hb _ _) (norm_nonneg _)) (norm_nonneg _)).trans
      (majorant_le hn f p)

theorem schur (hG : Measurable (Function.uncurry G)) (_hm : Measurable H)
    (hn : ∀ v, 0 ≤ H v) (hI : Integrable H) (hb : ∀ ξ ζ, ‖G ξ ζ‖ ≤ H (ξ-ζ)) (f : Scalar) :
    Integrable (integrand G f) ∧ (∫ p, ‖integrand G f p‖) ≤ (∫ v, H v) * ‖f‖^2 := by
  have hd := dominated hn hb f
  have hi := majorant_integrable hI f
  have ht := hi.mono' (integrand_measurable hG f).aestronglyMeasurable (.of_forall hd)
  exact ⟨ht,(integral_mono ht.norm hi hd).trans_eq (majorant_integral hI f)⟩

theorem norm_integral_le (hG : Measurable (Function.uncurry G)) (hm : Measurable H)
    (hn : ∀ v, 0 ≤ H v) (hI : Integrable H) (hb : ∀ ξ ζ, ‖G ξ ζ‖ ≤ H (ξ-ζ)) (f : Scalar) :
    ‖∫ p, integrand G f p‖ ≤ (∫ v, H v) * ‖f‖^2 :=
  (norm_integral_le_integral_norm _).trans (schur hG hm hn hI hb f).2

theorem weighted (hG : Measurable (Function.uncurry G)) (hm : Measurable H)
    (hn : ∀ v, 0 ≤ H v) (hI : Integrable (fun v => ‖v‖ * H v))
    (hb : ∀ ξ ζ, ‖G ξ ζ‖ ≤ H (ξ-ζ)) (f : Scalar) :
    Integrable (fun p : X × X => ‖p.1-p.2‖ * ‖integrand G f p‖) ∧
    (∫ p : X × X, ‖p.1-p.2‖ * ‖integrand G f p‖) ≤ (∫ v, ‖v‖ * H v) * ‖f‖^2 := by
  let K := fun x y => ‖x-y‖ • G x y
  have hk : Measurable (Function.uncurry K) :=
    (measurable_fst.sub measurable_snd).norm.smul hG
  have he (ξ ζ) : ‖K ξ ζ‖ ≤ ‖ξ-ζ‖ * H (ξ-ζ) := by
    simp only [K,norm_smul,norm_norm]
    exact mul_le_mul_of_nonneg_left (hb _ _) (norm_nonneg _)
  have heq (p : X × X) : ‖integrand K f p‖ = ‖p.1-p.2‖ * ‖integrand G f p‖ := by
    simp only [norm_integrand,K,norm_smul,norm_norm,mul_assoc]
  obtain ⟨hi,hb'⟩ := schur hk (measurable_norm.mul hm)
    (fun v => mul_nonneg (norm_nonneg _) (hn v)) hI he f
  simpa only [heq,Pi.mul_apply] using And.intro hi.norm hb'

theorem weighted_integrand (hG : Measurable (Function.uncurry G)) (hm : Measurable H)
    (hn : ∀ v, 0 ≤ H v) (hI : Integrable (fun v => ‖v‖ * H v))
    (hb : ∀ ξ ζ, ‖G ξ ζ‖ ≤ H (ξ-ζ)) (f : Scalar) :
    Integrable (fun p : X × X => ‖p.1-p.2‖ • integrand G f p) ∧
    ‖∫ p : X × X, ‖p.1-p.2‖ • integrand G f p‖ ≤ (∫ v, ‖v‖ * H v) * ‖f‖^2 := by
  have hh := weighted hG hm hn hI hb f
  have ha : Measurable (fun p : X × X => ‖p.1-p.2‖ • integrand G f p) :=
    (measurable_fst.sub measurable_snd).norm.smul (integrand_measurable hG f)
  refine ⟨(integrable_norm_iff ha.aestronglyMeasurable).mp ?_,
    (norm_integral_le_integral_norm _).trans ?_⟩
  · simpa only [norm_smul,norm_norm] using hh.1
  simpa only [norm_smul,norm_norm] using hh.2

end Curvature.FIO.CubeKernel
