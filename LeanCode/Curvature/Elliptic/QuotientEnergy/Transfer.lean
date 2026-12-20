import Curvature.Elliptic.QuotientEnergy.Limit
import Curvature.Elliptic.QuotientEnergy

/-!
# Transfer of square-integrable difference estimates

It suffices to bound the unnormalized differences of the original
gradient by a constant times the step. The weak cluster limit then
supplies a preliminary global Hessian. The sharp estimate in
`conclusion_of_hessian` is independent of that constant.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius RealInnerProductSpace

noncomputable section

namespace Curvature.Elliptic.QuotientEnergy

open Sobolev DifferenceQuotient

variable {q : Field Mat} {a b M : ℝ} {u : DotH1 ℝ ℝ} {r : L2Field ℝ} {F : H1 ℝ Point}
    {G : Field Point}

def ShiftBound (G : Field Point) : Prop :=
  ∀ k : Index, ∃ C : ℝ, ∀ t > 0, n₂ (shift (t • axis k) G - G) ≤ C * t

theorem hessian_of_shift_bound {v : Field ℝ} (hv : WeakGradient ⊤ v G)
    (hg : MemLp G 2 volume) (h : ShiftBound G) :
    ∃ D : Field (Hessian ℝ), MemLp D 2 volume ∧ WeakHessian ⊤ v D := by
  have hex (k j : Index) : ∃ g : Field ℝ, MemLp g 2 volume ∧
      Partial ⊤ k (fun x => G x j) g := by
    obtain ⟨C,hC⟩ := h k
    apply partial_of_shift_bound (hg.eval_piLp j) k (C := C)
    intro t ht
    refine le_trans ?_ (hC t ht)
    exact ENNReal.toReal_mono ((shift_mem hg _).sub hg).2.ne (eLpNorm_mono
      fun x => PiLp.norm_apply_le ((shift (t • axis k) G - G) x) j)
  choose g hm hd using hex
  let D : Field (Hessian ℝ) := fun x => WithLp.toLp 2 fun k => WithLp.toLp 2 fun j => g k j x
  exact ⟨D, memLp_piLp_iff.mpr (fun k => memLp_piLp_iff.mpr (hm k)),
    (weak_hessian_iff hv).mpr hd⟩

theorem conclusion_of_shift_bound (h : Ellipticity q a b M)
    (he : Equation q u.gradient r F.value) (hb : ShiftBound u.gradient) :
    ∃ H : H1 ℝ Point, Conclusion q a M u r F H := by
  obtain ⟨D, hm, hd⟩ := hessian_of_shift_bound u.weak (Lp.memLp u.gradient) hb
  exact conclusion_of_hessian h he hm hd

theorem test_shift_bound {f : Field ℝ} (hf : MemLp f 2 volume)
    (k : Index) (φ : Test ⊤) (t : ℝ) :
    |testShift f φ (t • axis k) - testShift f φ 0| ≤ n₂ f * n₂ (classicalGradient φ) * |t| := by
  obtain ⟨hs, hd⟩ := testShift_smooth hf φ k
  let p := fun s : ℝ => testShift f φ (s • axis k)
  have he (s : ℝ) : HasDerivAt p (fderiv ℝ (testShift f φ) (s • axis k) (axis k)) s := by
    simpa only [one_smul] using! (hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).smul_const (axis k))
  have hb (s : ℝ) : ‖deriv p s‖ ≤ n₂ f * n₂ (classicalGradient φ) := by
    let y := s • axis k
    have hc := cauchy (mem_along k (shift_mem hf y)) (Homogeneous.gradient_mem φ)
    rw [n₂_along, shift_norm hf] at hc
    rw [(he s).deriv, hd, norm_neg, Real.norm_eq_abs]
    refine le_trans (le_of_eq ?_) hc
    apply congrArg abs
    apply integral_congr_ae
    filter_upwards with x
    rw [along_inner, shift, testD_cons, testD_nil, mul_comm]
    rfl
  have h := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (he s).differentiableAt) (fun s _ => hb s) (mem_univ 0) (mem_univ t)
  simpa only [p, zero_smul, sub_zero, Real.norm_eq_abs] using h

end Curvature.Elliptic.QuotientEnergy
