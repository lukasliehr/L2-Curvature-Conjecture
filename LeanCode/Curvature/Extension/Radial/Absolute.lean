import Curvature.Extension.Radial.ShellOperators
import Curvature.Extension.Radial.ShellSeries
import Curvature.Sobolev.HomogeneousConvolution.Summed

/-!
# Absolute convergence of homogeneous convolution

Summing the shell bounds for the complexified norms gives pointwise
summability of the absolute integrals. The disjoint union theorem then
identifies the sum with the integral on the whole space.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff

noncomputable section

namespace Curvature.Extension.Radial

open Curvature.Extension.Classical (p p_pos p_continuous)

variable {e : ℕ} {K f : X → ℂ}

private def magnitude (f : X → ℂ) (x : X) : ℂ := ‖f x‖

private theorem magnitude_homogeneous {m : ℤ} (h : Homogeneous m K) :
    Homogeneous m (magnitude K) := by
  intro t ht x hx
  unfold magnitude
  rw [h t ht x hx, norm_smul, Real.norm_of_nonneg (zpow_pos ht _).le,
    Complex.ofReal_mul, Complex.real_smul]

private theorem magnitude_mem (hf : MemLp (fun x => p x • f x) 2) :
    MemLp (fun x => p x • magnitude f x) 2 := by
  refine hf.of_le (p_continuous.aestronglyMeasurable.smul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (measurable_of_weighted hf).norm)) ?_
  filter_upwards with x
  simp only [norm_smul, magnitude, Complex.norm_of_nonneg (norm_nonneg _), le_refl]

theorem convolve_piece (K f : X → ℂ) (j : ℕ) (x : X) :
    convolve K (piece f j) x = ∫ y in shell j, K (x-y) * f y := by
  rw [convolve_swap, ← integral_indicator (measurableSet_shell j)]
  simp_rw [indicator_mul_right (shell j) (fun y => K (x-y)) f]
  rfl

private theorem magnitude_convolve (K f : X → ℂ) (j : ℕ) (x : X) :
    ‖convolve (magnitude K) (piece (magnitude f) j) x‖ =
      ∫ y in shell j, ‖K (x-y) * f y‖ := by
  rw [convolve_piece]
  simp_rw [magnitude, norm_mul, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, Complex.norm_of_nonneg
    (integral_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))]

theorem convolve_piece_integrable (hi : ∀ A, IntegrableOn K (ball 0 A))
    (hf : MemLp (fun x => p x • f x) 2) (j : ℕ) :
    ∀ᵐ x, IntegrableOn (fun y => K (x-y) * f y) (shell j) := by
  obtain ⟨L,hL⟩ := piece_bounded f j
  filter_upwards [Dyadic.convolve_ae_integrable hi (piece_L2 hf j).1 hL] with x hx
  rw [← integrable_indicator_iff (measurableSet_shell j)]
  have he := (volume.measurePreserving_sub_left x).integrable_comp_of_integrable hx
  simp only [Function.comp_def, sub_sub_cancel] at he
  rw [show (shell j).indicator (fun y => K (x-y) * f y) = (fun y => K (x-y) * piece f j y) from
    funext fun _ => indicator_mul_right (shell j) (fun y => K (x-y)) f]
  exact he

theorem convolve_piece_summable (he : e = 1 ∨ e = 2) (hK : Homogeneous ((e : ℤ)-3) K)
    (h0 : K 0 = 0) (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x)
    (hf : MemLp (fun x => p x • f x) 2) :
    ∀ᵐ x, Summable (fun j => ∫ y in shell j, ‖K (x-y) * f y‖) := by
  have hc' : ContinuousOn (magnitude K) ({0}ᶜ : Set X) := by
    exact Complex.continuous_ofReal.comp_continuousOn
      (ContinuousOn.norm (fun x hx => (hc x hx).continuousAt.continuousWithinAt))
  have hi : ∀ A, IntegrableOn (magnitude K) (ball 0 A) := fun A =>
    (homogeneous_integrableOn_ball he hK h0 hc A).norm.ofReal
  obtain ⟨C,hC,h⟩ := convolve_shell (show e ≤ 2 by omega) (magnitude_homogeneous hK)
    (by simp [magnitude,h0]) hc' hi
  let G (j : ℕ) := convolve (magnitude K) (piece (magnitude f) j)
  have hm (j : ℕ) : AEStronglyMeasurable (fun x => gainWeight e x • G j x) volume :=
    (gainWeight_continuous e).aestronglyMeasurable.smul (convolve_aestronglyMeasurable
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (measurable_off_zero hc).norm)
      (piece_L2 (magnitude_mem hf) j).1.1)
  have H := (shell_series (magnitude_mem hf) hC hm (h (magnitude_mem hf))).1
  filter_upwards [H] with x hx
  refine ((hx.mul_left (gainWeight e x)⁻¹).congr fun j => ?_)
  rw [norm_smul, Real.norm_of_nonneg (gainWeight_pos e x).le, inv_mul_cancel_left₀
    (gainWeight_pos e x).ne']
  exact magnitude_convolve K f j x

theorem absolute_convolution (he : e = 1 ∨ e = 2) (hK : Homogeneous ((e : ℤ)-3) K)
    (h0 : K 0 = 0) (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x)
    (hf : MemLp (fun x => p x • f x) 2) :
    (∀ᵐ x, Integrable (fun y => K (x-y) * f y)) ∧
    (fun x => ∑' j, convolve K (piece f j) x) =ᵐ[volume] convolve K f := by
  have hi := homogeneous_integrableOn_ball he hK h0 hc
  apply eventually_and.mp
  filter_upwards [ae_all_iff.mpr (convolve_piece_integrable hi hf),
    convolve_piece_summable he hK h0 hc hf] with x hx hs
  have hu := integrableOn_iUnion_of_summable_integral_norm hx hs
  have heq := integral_iUnion measurableSet_shell shell_disjoint hu
  rw [shell_cover, integrableOn_univ] at hu
  rw [shell_cover, setIntegral_univ] at heq
  refine ⟨hu, ?_⟩
  simp_rw [convolve_piece]
  exact heq.symm.trans (convolve_swap _ _ _).symm

end Curvature.Extension.Radial
