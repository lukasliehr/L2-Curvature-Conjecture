import Curvature.Sharp.Interpolation.Minimum

/-!
# Attainment on the complex Sobolev endpoint

In `sc:sharp:interpolation` (a), the right endpoint is embedded
by its physical realization. The completed square compares the
chosen decomposition to every other one in the Hilbert space.
-/

open Filter MeasureTheory FourierTransform Set
open scoped ENNReal NNReal Real Topology InnerProductSpace
noncomputable section

namespace Curvature.Sharp.Interpolation
open Sobolev (L2Class Domain Hs weight weight_pos continuous_weight)
open Curvature.Interpolation (Pair inclusion c c_pos)

variable {r s : ℝ} {d : ℕ} {E : Type*} [NormedAddCommGroup E]

variable [InnerProductSpace ℂ E] [CompleteSpace E]

def complexPair (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] : Pair ℂ (L2Class 2 E) (L2Class 2 E) (Hs 1 2 E) :=
  inclusion (Hs.physical zero_le_one).toLinearMap (Hs.physical_injective zero_le_one)

theorem complex_total (f : L2Class 2 E) : f ∈ (complexPair E).total :=
  Pair.mem_inclusion _ f

theorem minimizer (hr : 0 < r) (f : L2Class d E) :
    ∃ v : Hs 1 d E, v.frequency =ᵐ[volume] chosen r (𝓕 f : L2Class d E) :=
  (Hs.existsUnique_of_frequency (selected_mem hr (𝓕 f))).exists

def energy (r : ℝ) (f : L2Class d E) (v : Hs 1 d E) (ξ : Domain d) :=
  ‖(𝓕 f : L2Class d E) ξ - v.frequency ξ‖^2 +
    r^2 * (weight ξ ^ 2 * ‖v.frequency ξ‖^2)

theorem energy_integral (r : ℝ) (f : L2Class d E) (v : Hs 1 d E) :
    Integrable (energy r f v) ∧ (∫ ξ, energy r f v ξ) =
      ‖f - Hs.physical zero_le_one v‖^2 + r^2 * ‖v‖^2 := by
  let g := f - Hs.physical zero_le_one v
  let h := 𝓕 g
  have he : (h : Domain d → E) =ᵐ[volume] fun ξ => (𝓕 f : L2Class d E) ξ - v.frequency ξ := by
    have hh : h = 𝓕 f - 𝓕 (Hs.physical zero_le_one v) :=
      (Lp.fourierTransformₗᵢ (Domain d) E).map_sub _ _
    rw [hh]
    filter_upwards [Lp.coeFn_sub (𝓕 f) (𝓕 (Hs.physical zero_le_one v)),
      Hs.fourier_physical zero_le_one v] with ξ h₁ h₂
    exact h₁.trans (congrArg (_ - ·) h₂)
  have hc : (fun ξ => ‖h ξ‖^2 + r^2 * (weight ξ ^ 2 * ‖v.frequency ξ‖^2))
      =ᵐ[volume] energy r f v :=
    he.mono fun ξ hξ => by simp only [energy,hξ]
  have hv : Integrable fun ξ => weight ξ ^ 2 * ‖v.frequency ξ‖^2 := by
    simpa only [mul_one,Real.rpow_two] using v.integrable_weighted_sq
  have hu : (∫ ξ, weight ξ ^ 2 * ‖v.frequency ξ‖^2) = ‖v‖^2 := by
    simpa only [mul_one,Real.rpow_two] using v.norm_sq_eq_integral.symm
  have hh := Sobolev.l2_sq_integrable h
  refine ⟨(hh.add (hv.const_mul (r^2))).congr hc,?_⟩
  rw [← integral_congr_ae hc,integral_add hh (hv.const_mul _),integral_const_mul,
    hu,← Sobolev.l2_norm_sq,show ‖h‖ = ‖g‖ from Lp.norm_fourier_eq g]

theorem cost_lower (r : ℝ) (f : L2Class d E) (v : Hs 1 d E) :
    (∫ ξ, density r (𝓕 f : L2Class d E) ξ) ≤
      ‖f - Hs.physical zero_le_one v‖^2 + r^2 * ‖v‖^2 := by
  obtain ⟨h,he⟩ := energy_integral r f v
  rw [← he]
  refine integral_mono (density_integrable _ _) h fun ξ => ?_
  rw [energy,complete_square]
  exact le_add_of_nonneg_right (by positivity)

theorem cost_exact {f : L2Class d E} {v : Hs 1 d E}
    (hv : v.frequency =ᵐ[volume] chosen r (𝓕 f : L2Class d E)) :
    ‖f - Hs.physical zero_le_one v‖^2 + r^2 * ‖v‖^2 =
      ∫ ξ, density r (𝓕 f : L2Class d E) ξ := by
  rw [← (energy_integral r f v).2]
  apply integral_congr_ae
  filter_upwards [hv] with ξ hξ
  rw [energy,complete_square,hξ,chosen,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero,add_zero]
  rfl

theorem complex_K (hr : 0 < r) (f : L2Class 2 E) :
    (complexPair E).K r f ^ 2 = ∫ ξ, density r (𝓕 f : L2Class 2 E) ξ := by
  obtain ⟨v,hv⟩ := minimizer hr f
  refine Eq.trans ?_ (cost_exact hv)
  refine (complexPair E).K_sq_minimum (complex_total f) hr ?_ ?_
  · exact sub_add_cancel _ _
  intro x y he
  change x + Hs.physical zero_le_one y = f at he
  rw [show x = _ from eq_sub_of_add_eq he,cost_exact hv]
  exact cost_lower _ _ _

end Curvature.Sharp.Interpolation
