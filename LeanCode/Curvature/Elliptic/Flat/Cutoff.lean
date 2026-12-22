import Curvature.Analysis.CalderonZygmund.Newton
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Cutoffs of a Newton potential and averages at infinity

Preparation for Lemma `st:fd154-1:harmonic`. The Laplacian of the cut potential is the
source up to an error of size `R⁻³` on the annulus. Averages over balls of radius `2R` of
a function in a finite Lebesgue class tend to zero.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Elliptic.Flat
open CZ
open Sobolev (axis)
open RadialCutoff (c₀ c₀_ge)

section Product
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : X → ℝ} {f : X → E}

theorem D_smul (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    D i (fun x => a x • f x) = fun x => a x • D i f x + D i a x • f x := by
  funext x
  have h := (ha.differentiable (by simp) x).hasFDerivAt.smul
    (hf.differentiable (by simp) x).hasFDerivAt
  exact (DFunLike.congr_fun h.fderiv (axis i)).trans rfl

theorem D_add {g h : X → E} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (i : Fin 3) :
    D i (fun x => g x + h x) = fun x => D i g x + D i h x := by
  funext x
  change fderiv ℝ (fun x => g x + h x) x (axis i) = _
  rw [fderiv_fun_add (hg.differentiable (by simp) x) (hh.differentiable (by simp) x)]
  rfl

theorem laplacian_smul (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (x : X) :
    laplacian (fun x => a x • f x) x =
      a x • laplacian f x + ∑ i, ((2 * D i a x) • D i f x + D i (D i a) x • f x) := by
  rw [laplacian,laplacian,Finset.smul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_smul ha hf,D_add (g := fun x => a x • D i f x) (h := fun x => D i a x • f x)
    (ha.smul (D_smooth i hf)) ((D_smooth i ha).smul hf),D_smul ha (D_smooth i hf),D_smul (D_smooth i ha) hf]
  module

theorem laplacian_congr {f g : X → E} {x : X} (h : f =ᶠ[𝓝 x] g) : laplacian f x = laplacian g x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ : D i f =ᶠ[𝓝 x] D i g := (h.fderiv (𝕜 := ℝ)).mono fun y hy => by
    change fderiv ℝ f y _ = _
    rw [hy]
    rfl
  change fderiv ℝ (D i f) x _ = _
  rw [h₁.fderiv_eq]
  rfl

end Product

theorem second {R : ℝ} (hR : 0 < R) (i : Fin 3) (x : X) :
    ‖D i (D i (Cut.χ R)) x‖ ≤ c₀ * (R⁻¹) ^ 2 := by
  have h := (RadialCutoff.jet_bounds (by decide : 3 ≤ 3) hR (by linarith : R < 2*R) (0:X) x).2
  rw [show 2*R-R = R by ring] at h
  have hc := (Cut.smooth hR).fderiv_right (m := ∞) (by simp)
  have he : D i (D i (Cut.χ R)) x = Extension.Ball.Density.D₂ (Cut.χ R) x i i := by
    have hd := ((hc.differentiable (by simp) x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (axis i : X) x))
    refine (DFunLike.congr_fun hd.fderiv (axis i)).trans ?_
    simp [Extension.Ball.Density.D₂,Extension.Ball.Density.second,Extension.Ball.Density.first]
  rw [he]
  exact (PiLp.norm_apply_le _ i).trans ((PiLp.norm_apply_le _ i).trans h)

variable {ψ : X → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ)
include hψ hk

/-- The decay of the potential itself. -/
theorem potential_decay {x : X} (hx : 0 < ‖x‖) (hy : ∀ y ∈ tsupport ψ, 2*‖y‖ ≤ ‖x‖) :
    ‖potential ψ x‖ ≤ (∫ y, ‖ψ y‖) * ‖x‖⁻¹ := by
  have hi := potential_integrable hψ hk x
  rw [potential,convolve_swap,mul_comm,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono hi.norm
    ((hψ.continuous.integrable_of_hasCompactSupport hk).norm.const_mul _) fun y => ?_)
  dsimp only
  by_cases hm : y ∈ tsupport ψ
  · rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hd : ‖x‖ / 2 ≤ ‖x-y‖ := by linarith [norm_sub_norm_le x y,hy y hm]
    have hp : 0 < ‖x-y‖ := (half_pos hx).trans_le hd
    rw [Real.norm_eq_abs,N_abs,← mul_inv]
    refine inv_anti₀ hx ?_
    nlinarith [Real.two_le_pi]
  · simp [image_eq_zero_of_notMem_tsupport hm]

theorem potential_D_decay (i : Fin 3) {x : X} (hx : 0 < ‖x‖)
    (hy : ∀ y ∈ tsupport ψ, 2*‖y‖ ≤ ‖x‖) :
    ‖D i (potential ψ) x‖ ≤ (∫ y, ‖ψ y‖) * (‖x‖⁻¹) ^ 2 := by
  obtain ⟨hi,he⟩ := potential_gradient hψ hk i x
  rw [he,convolve_swap,mul_comm,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono hi.norm
    ((hψ.continuous.integrable_of_hasCompactSupport hk).norm.const_mul _) fun y => ?_)
  dsimp only
  by_cases hm : y ∈ tsupport ψ
  · rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ((G_far i hx (hy _ hm)).trans ?_) (norm_nonneg _)
    rw [invSquare,inv_pow]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi]))
  · simp [image_eq_zero_of_notMem_tsupport hm]

/-- The error of the cut potential. -/
theorem cut_error {R : ℝ} (hR : 0 < R) (hs : ∀ y ∈ tsupport ψ, 2*‖y‖ ≤ R) (x : X) :
    ‖laplacian (fun x => Cut.χ R x • potential ψ x) x - ψ x‖ ≤
      (closedBall (0:X) (2*R)).indicator (fun _ => 9 * c₀ * (∫ y, ‖ψ y‖) * (R⁻¹) ^ 3) x := by
  have hc : (0:ℝ) < c₀ := zero_lt_one.trans_le c₀_ge
  have hI : 0 ≤ ∫ y, ‖ψ y‖ := integral_nonneg fun _ => norm_nonneg _
  have hn : 0 ≤ (closedBall (0:X) (2*R)).indicator
      (fun _ => 9 * c₀ * (∫ y, ‖ψ y‖) * (R⁻¹) ^ 3) x :=
    indicator_nonneg (fun _ _ => by positivity) x
  rcases le_or_gt ‖x‖ R with hx | hx
  · have he : (fun x => Cut.χ R x • potential ψ x) =ᶠ[𝓝 x] potential ψ := by
      filter_upwards [Cut.inner hR hx] with y hy
      rw [hy,one_smul]
    rwa [laplacian_congr he,laplacian_potential hψ hk,sub_self,norm_zero]
  have hz : ψ x = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hm => ?_
    linarith [hs x hm]
  rw [hz,sub_zero]
  rcases le_or_gt ‖x‖ (2*R) with hx' | hx'
  swap
  · have he : (fun x => Cut.χ R x • potential ψ x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Cut.outer hR hx'.le] with y hy
      rw [hy,zero_smul]
    have h₀ : laplacian (fun _ : X => (0:ℝ)) x = 0 := by
      have (i : Fin 3) : D i (fun _ : X => (0:ℝ)) = fun _ => 0 := by
        funext y
        simp [D]
      simp only [laplacian,this,Finset.sum_const_zero]
    rwa [laplacian_congr he,h₀,norm_zero]
  rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hx'),
    laplacian_smul (Cut.smooth hR) (potential_smooth hψ hk),laplacian_potential hψ hk,hz,smul_zero,
    zero_add]
  have hp : 0 < ‖x‖ := hR.trans hx
  have hy (y : X) (hm : y ∈ tsupport ψ) : 2*‖y‖ ≤ ‖x‖ := (hs y hm).trans hx.le
  have hr : ‖x‖⁻¹ ≤ R⁻¹ := inv_anti₀ hR hx.le
  have h₀ : ‖potential ψ x‖ ≤ (∫ y, ‖ψ y‖) * R⁻¹ :=
    (potential_decay hψ hk hp hy).trans (by gcongr)
  have h₁ (i : Fin 3) : ‖D i (potential ψ) x‖ ≤ (∫ y, ‖ψ y‖) * (R⁻¹) ^ 2 :=
    (potential_D_decay hψ hk i hp hy).trans (by gcongr)
  refine (norm_sum_le _ _).trans ?_
  have hb (i : Fin 3) : ‖(2 * D i (Cut.χ R) x) • D i (potential ψ) x +
      D i (D i (Cut.χ R)) x • potential ψ x‖ ≤ 3 * c₀ * (∫ y, ‖ψ y‖) * (R⁻¹) ^ 3 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,norm_mul,Real.norm_two]
    calc _ ≤ 2 * (c₀ * R⁻¹) * ((∫ y, ‖ψ y‖) * (R⁻¹) ^ 2) +
          (c₀ * (R⁻¹) ^ 2) * ((∫ y, ‖ψ y‖) * R⁻¹) := by
          gcongr
          exacts [Cut.first hR i x,h₁ i,second hR i x]
      _ = _ := by ring
  refine (Finset.sum_le_sum fun i _ => hb i).trans (le_of_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  ring

end Curvature.Elliptic.Flat
