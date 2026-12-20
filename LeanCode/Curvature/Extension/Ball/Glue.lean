import Curvature.Extension.Ball.Notation

/-!
# Smooth gluing along the parameter hyperplane

Matching the full jets gives a derivative in every direction at the seam.
The estimate below takes a common neighbourhood for the two remainders.
-/

open Filter
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Ball

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : X × ℝ → E}

def join (f g : X × ℝ → E) (p : X × ℝ) : E := if p.2 ≤ 0 then f p else g p

private theorem join_deriv (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (he : ∀ x, f (x, 0) = g (x, 0))
    (hd : ∀ x, fderiv ℝ f (x, 0) = fderiv ℝ g (x, 0)) (p : X × ℝ) :
    HasFDerivAt (join f g) (join (fderiv ℝ f) (fderiv ℝ g) p) p := by
  rcases lt_trichotomy p.2 0 with h|h|h
  · rw [join, if_pos h.le]
    apply (hf p).hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact if_pos (show y.2 < 0 from hy).le
  · have he' : f p = g p := by simpa [← h] using he p.1
    have hd' : fderiv ℝ f p = fderiv ℝ g p := by simpa [← h] using hd p.1
    have h₁ := Asymptotics.isLittleO_iff.mp
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp (hf p).hasFDerivAt)
    have h₂ := Asymptotics.isLittleO_iff.mp
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp (hg p).hasFDerivAt)
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [h₁ hc, h₂ hc] with y hy hy'
    simp only [join, if_pos h.le]
    split
    · exact hy
    · rw [he', hd']
      exact hy'
  · rw [join, if_neg h.not_ge]
    apply (hg p).hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact if_neg (show 0 < y.2 from hy).not_ge

theorem smooth_join (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : ∀ (m : ℕ) (x : X), iteratedFDeriv ℝ m f (x, 0) = iteratedFDeriv ℝ m g (x, 0)) :
    ContDiff ℝ ∞ (join f g) := by
  have hd (m : ℕ) := join_deriv
    (hf.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top m))
    (hg.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top m))
    (he m) (fun x => by
      rw [fderiv_iteratedFDeriv, fderiv_iteratedFDeriv, Function.comp_apply,
        Function.comp_apply, he])
  have hj (m : ℕ) : iteratedFDeriv ℝ m (join f g) =
      join (iteratedFDeriv ℝ m f) (iteratedFDeriv ℝ m g) := by
    induction m with
    | zero =>
      ext p v
      by_cases hp : p.2 ≤ 0 <;> simp [join, hp]
    | succ m ih =>
      rw [iteratedFDeriv_succ_eq_comp_left, ih, iteratedFDeriv_succ_eq_comp_left,
        iteratedFDeriv_succ_eq_comp_left]
      funext p
      rw [Function.comp_apply, (hd m p).fderiv]
      by_cases hp : p.2 ≤ 0 <;> simp only [join, hp, ite_true, ite_false, Function.comp_apply]
  have h (m : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ m (join f g)) := by
    rw [hj]
    exact fun p => (hd m p).differentiableAt
  exact contDiff_iff_continuous_differentiable.mpr
    ⟨fun m _ => (h m).continuous, fun m _ => h m⟩

end Curvature.Extension.Ball
