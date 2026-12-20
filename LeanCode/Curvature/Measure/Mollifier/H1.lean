import Curvature.Measure.Mollifier.Convergence
import Curvature.Measure.Mollifier.Weak
import Curvature.Sobolev.SchwartzCoordinates

/-!
# Compactly supported approximation in H¹

The gradient array is mollified in its Euclidean product norm. This gives
one smooth field and one choice of radius for the two approximation errors,
as required in the homogeneous Sobolev estimate.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology

namespace Curvature.Sobolev

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Domain d → E} {G : Domain d → Gradient d E}

theorem Mollifier.gradient_convolve [CompleteSpace E] (ρ : Mollifier (Domain d))
    {δ : ℝ} (hδ : 0 < δ) (h : HasWeakGradient ⊤ f G) (hG : LocallyIntegrable G) :
    (fun x ↦ WithLp.toLp 2 fun j ↦ fderiv ℝ (ρ.convolve hδ f) x (axis j)) =
      ρ.convolve hδ G := by
  funext x
  apply PiLp.ext
  intro j
  let L : Gradient d E →L[ℝ] E := PiLp.proj 2 (fun _ : Fin d ↦ E) j
  have he := L.integral_comp_comm (ρ.integrable_convolution hδ hG x)
  simp_rw [map_smul] at he
  exact (ρ.weak_derivative_global hδ (h.2 j) x).trans he

theorem exists_compact_H1_approximation [FiniteDimensional ℝ E]
    (h : HasWeakGradient ⊤ f G) (hf : MemLp f 2) (hG : MemLp G 2)
    (hk : HasCompactSupport f) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : Domain d → E, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
      eLpNorm (g-f) 2 volume < ε ∧
      eLpNorm ((fun x ↦ WithLp.toLp 2 fun j ↦ fderiv ℝ g x (axis j)) - G) 2 volume < ε := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨ρ, -⟩ := exists_unit_mollifier (V := Domain d)
  have hr (n : ℕ) : 0 < 1 / ((n:ℝ) + 1) := by positivity
  have ha := ρ.tendsto_convolve (by norm_num) (by simp) hf hr tendsto_one_div_add_atTop_nhds_zero_nat
  have hb := ρ.tendsto_convolve (by norm_num) (by simp) hG hr tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn, hn'⟩ := ((ha.eventually (gt_mem_nhds hε)).and
    (hb.eventually (gt_mem_nhds hε))).exists
  refine ⟨ρ.convolve (hr n) f, ρ.compact_convolve (hr n) hk,
    ρ.contDiff_convolve (hr n) (hf.locallyIntegrable (by norm_num)), hn, ?_⟩
  rw [ρ.gradient_convolve (hr n) h (hG.locallyIntegrable (by norm_num))]
  exact hn'

end Curvature.Sobolev
