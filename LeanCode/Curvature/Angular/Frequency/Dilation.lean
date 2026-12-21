import Curvature.Sobolev.Fourier
import Curvature.Measure.Dilation

/-!
# Dilation of complex L² classes

For `st:fm074-1:angular-frequency`, pull back by division by a positive
real scalar. The pushforward of Borel volume is a constant multiple
of the original measure, so the construction works with every a.e.
representative, without requiring the chosen function to be Borel.
-/

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace Curvature.Angular.Frequency

open Sobolev (pairing)

abbrev Space (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :=
  Lp ℂ 2 (volume : Measure V)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {r : ℝ} (hr : 0 < r)

local notation "d" => Module.finrank ℝ V

def scale (r : ℝ) (x : V) := r⁻¹ • x

include hr in
theorem scale_volume :
    MeasurePreserving (scale (V := V) r) volume (ENNReal.ofReal (r ^ d) • volume) := by
  refine ⟨by unfold scale; fun_prop, ?_⟩
  unfold scale
  rw [Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'), inv_pow, inv_inv,
    abs_of_pos (pow_pos hr d)]

include hr in
theorem scale_quasi : Measure.QuasiMeasurePreserving (scale (V := V) r) volume volume :=
  ⟨(scale_volume hr).measurable, by
    rw [(scale_volume hr).map_eq]
    exact Measure.smul_absolutelyContinuous⟩

include hr in
theorem mem_scale {f : V → ℂ} (hf : MemLp f 2) : MemLp (f ∘ scale r) 2 :=
  (hf.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving (scale_volume hr)

private def pull (u : Space V) : Space V := (mem_scale hr (Lp.memLp u)).toLp _

private theorem pull_rep (u : Space V) :
    ⇑(pull hr u) =ᵐ[volume] (u : V → ℂ) ∘ scale r :=
  (mem_scale hr (Lp.memLp u)).coeFn_toLp

private theorem pull_mul {s : ℝ} (hs : 0 < s) (h : r * s = 1) (u : Space V) :
    pull hr (pull hs u) = u := by
  refine Lp.ext ((pull_rep hr _).trans (((scale_quasi hr).ae_eq_comp (pull_rep hs u)).trans ?_))
  refine .of_forall fun x => ?_
  simp only [Function.comp_apply, scale, smul_smul, ← mul_inv_rev, h, inv_one, one_smul]

/-- Pullback by `x ↦ x / r`, inverted by pullback by `x ↦ r x`. -/
def dilation : Space V ≃ₗ[ℂ] Space V where
  toFun := pull hr
  invFun := pull (inv_pos.mpr hr)
  left_inv := pull_mul (inv_pos.mpr hr) hr (inv_mul_cancel₀ hr.ne')
  right_inv := pull_mul hr (inv_pos.mpr hr) (mul_inv_cancel₀ hr.ne')
  map_add' u v := by
    refine Lp.ext ((pull_rep hr _).trans (((scale_quasi hr).ae_eq_comp
      (Lp.coeFn_add u v)).trans ?_))
    exact ((pull_rep hr u).add (pull_rep hr v)).symm.trans (Lp.coeFn_add _ _).symm
  map_smul' c u := by
    refine Lp.ext ((pull_rep hr _).trans (((scale_quasi hr).ae_eq_comp
      (Lp.coeFn_smul c u)).trans ?_))
    exact ((pull_rep hr u).const_smul c).symm.trans (Lp.coeFn_smul _ _).symm

theorem dilation_rep {u : Space V} {g : V → ℂ} (hg : ⇑u =ᵐ[volume] g) :
    ⇑(dilation hr u) =ᵐ[volume] g ∘ scale r :=
  (pull_rep hr u).trans ((scale_quasi hr).ae_eq_comp hg)

theorem dilation_pairing (u v : Space V) :
    pairing ℂ (dilation hr u) (dilation hr v) = (r ^ d : ℝ) • pairing ℂ u v := by
  let f (x) := ⟪v x,u x⟫_ℂ
  have hm := scale_volume (V := V) hr
  have hi : Integrable f (volume.map (scale r)) := by
    rw [hm.map_eq]
    exact (MeasureTheory.L2.integrable_inner v u).smul_measure ENNReal.ofReal_ne_top
  unfold pairing
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  calc
    _ = ∫ x, f (scale r x) := by
      refine integral_congr_ae ?_
      filter_upwards [dilation_rep hr (EventuallyEq.rfl (f := ⇑u)),
        dilation_rep hr (EventuallyEq.rfl (f := ⇑v))] with x hx hy
      rw [hx,hy]
      rfl
    _ = ∫ x, f x ∂volume.map (scale r) :=
      (integral_map hm.aemeasurable hi.aestronglyMeasurable).symm
    _ = _ := by
      rw [hm.map_eq, integral_smul_measure, ENNReal.toReal_ofReal (pow_pos hr d).le]

theorem dilation_norm (u : Space V) :
    ‖dilation hr u‖ = r ^ ((d : ℝ) / 2) * ‖u‖ := by
  have h := congrArg (RCLike.re (K := ℂ)) (dilation_pairing hr u u)
  have he : ‖dilation hr u‖ ^ 2 = r ^ d * ‖u‖ ^ 2 := by
    unfold pairing at h
    simpa only [inner_self_eq_norm_sq, RCLike.smul_re] using h
  rw [Real.rpow_div_two_eq_sqrt _ hr.le, Real.rpow_natCast]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul, Real.sq_sqrt hr.le, he]

end Curvature.Angular.Frequency
