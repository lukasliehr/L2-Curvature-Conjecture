import Curvature.DivCurl.Recovery.Sobolev.Kato
import Curvature.Optical.Lapse.Pairing.Bundle

/-!
# Scalar regularization on a smooth base

For `st:fm156-1:regularized-length`, use the regularizer from the
spatial Kato estimate. Monotonicity and the limit hold for every
decreasing positive sequence converging to zero. The smoothness
argument uses only the smooth squared length.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Optical.RegularizedLength

open DivCurl.Recovery.Kato (regularize)

variable {M : Type*} {f : M → ℝ} {a b : ℝ} {x : M}

theorem rational (ha : 0 < a) :
    regularize f a x = f x ^ 2 / (√(f x ^ 2 + a ^ 2) + a) := by
  apply (eq_div_iff (by positivity)).mpr
  rw [regularize,mul_comm,← sq_sub_sq,Real.sq_sqrt (by positivity),add_sub_cancel_right]

theorem antitone (ha : 0 < a) (hab : a ≤ b) :
    regularize f b x ≤ regularize f a x := by
  rw [rational ha,rational (ha.trans_le hab)]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (add_le_add (Real.sqrt_le_sqrt (by gcongr)) hab)

theorem converge (hf : 0 ≤ f x) {δ : ℕ → ℝ} (hd : ∀ j, 0 < δ j)
    (hm : Antitone δ) (hz : Tendsto δ atTop (𝓝 0)) :
    Monotone (fun j => regularize f (δ j) x) ∧
      Tendsto (fun j => regularize f (δ j) x) atTop (𝓝 (f x)) := by
  refine ⟨fun _ j h => antitone (hd j) (hm h),?_⟩
  have hc : Continuous (fun t => regularize f t x) := by unfold regularize; fun_prop
  simpa only [Function.comp_def,regularize,zero_pow (by decide : 2 ≠ 0),
    add_zero,Real.sqrt_sq hf,sub_zero] using hc.continuousAt.tendsto.comp hz

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H}
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x => f x ^ 2)) (ha : 0 < a)

include hf ha

theorem smooth : ContMDiff I 𝓘(ℝ,ℝ) ∞ (regularize f a) := by
  intro p
  have hh : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun y => √(f y ^ 2 + a ^ 2)) p :=
    ContDiffAt.comp_contMDiffAt (f := fun y => f y ^ 2 + a ^ 2)
      (Real.contDiffAt_sqrt (by positivity)) ((hf p).add (contMDiffAt_const (c := a^2)))
  exact hh.sub (contMDiffAt_const (c := a))

theorem derivative (p : M) (v : TangentSpace I p) {d : ℝ}
    (hd : mvfderiv I (fun x => f x ^ 2) p v = 2*d) :
    mvfderiv I (regularize f a) p v = d / √(f p ^ 2 + a^2) := by
  let u := fun y => f y ^ 2
  let φ := fun z : ℝ => √(z + a^2) - a
  have hφ : HasDerivAt φ (1 / (2 * √(u p + a^2))) (u p) := by
    have hh := ((hasDerivAt_id' (u p)).add_const (a^2)).sqrt
      (show u p + a^2 ≠ 0 by unfold u; positivity)
    simpa only [one_mul,mul_one] using hh.sub_const a
  have he := mfderiv_comp p hφ.differentiableAt.mdifferentiableAt (hf.mdifferentiable (by simp) p)
  rw [mfderiv_eq_fderiv] at he
  refine (DFunLike.congr_fun he v).trans ?_
  change fderiv ℝ φ (u p) (mvfderiv I u p v) = _
  rw [fderiv_eq_deriv_mul,hφ.deriv,show mvfderiv I u p v = _ from hd]
  unfold u
  ring

end Curvature.Optical.RegularizedLength
