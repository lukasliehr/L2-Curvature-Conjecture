import Curvature.Geometry.LocalInverse
import Curvature.Wave.Background
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Real calculus for the geometric arguments

Remark 10.1 (`st:geometry:background`). Chain rules, second derivatives,
the inverse on one open set, finite products, and interval increments.
-/

open Filter Set Topology
open scoped ContDiff

namespace Curvature.GeometryBackground

variable {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ∞ω}

theorem chain {f : E → F} {g : F → G} {x : E} {L : E →L[ℝ] F} {M : F →L[ℝ] G}
    (hf : HasFDerivAt f L x) (hg : HasFDerivAt g M (f x)) :
    HasFDerivAt (g ∘ f) (M.comp L) x ∧
    (ContDiffAt ℝ k f x → ContDiffAt ℝ k g (f x) → ContDiffAt ℝ k (g ∘ f) x) :=
  ⟨hg.comp _ hf, fun h₁ h₂ => h₂.comp _ h₁⟩

theorem curve_chain {c : ℝ → E} {I : Set ℝ} {t : ℝ} {v : E} {P : E → F}
    (hc : HasDerivWithinAt c v I t) (hP : DifferentiableAt ℝ P (c t)) :
    HasDerivWithinAt (P ∘ c) (fderiv ℝ P (c t) v) I t :=
  hP.hasFDerivAt.comp_hasDerivWithinAt t hc

theorem partial_regularity {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (k + 1) f U) (v : E) :
    ContDiffOn ℝ k (fun x => fderiv ℝ f x v) U :=
  (hf.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const

theorem mixed_second {f : E → F} {p : E} (hf : ContDiffAt ℝ 2 f p) (v w : E) :
    fderiv ℝ (fun x => fderiv ℝ f x w) p v = fderiv ℝ (fderiv ℝ f) p v w ∧
    fderiv ℝ (fderiv ℝ f) p v w = fderiv ℝ (fderiv ℝ f) p w v := by
  refine ⟨?_, hf.isSymmSndFDerivAt (by simp) v w⟩
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

/-- The inverse belongs to one fixed partial homeomorphism. -/
theorem inverse_at [CompleteSpace E] {f : E → F} {x : E} {L : E ≃L[ℝ] F}
    (hk : k ≠ 0) (hf : ContDiffAt ℝ k f x) (hd : HasFDerivAt f (L : E →L[ℝ] F) x) :
    ∃ H : OpenPartialHomeomorph E F, ⇑H = f ∧ x ∈ H.source ∧
      ∀ z ∈ H.source, H z ∈ H.target ∧ H.symm (H z) = z ∧
        ∀ A : E ≃L[ℝ] F, ContDiffAt ℝ k f z → HasFDerivAt f (A : E →L[ℝ] F) z →
        ContDiffAt ℝ k H.symm (H z) := by
  let H := hf.toOpenPartialHomeomorph f hd hk
  refine ⟨H, rfl, hf.mem_toOpenPartialHomeomorph_source hd hk, fun z hz =>
    ⟨H.map_source hz, H.left_inv hz, fun A h₁ h₂ => ?_⟩⟩
  apply H.contDiffAt_symm (f₀' := A) (H.map_source hz) <;> rw [H.left_inv hz]
  · exact h₂
  · exact h₁

theorem finite_derivatives {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f : ι → E → ℝ} {L : ι → E →L[ℝ] ℝ} {p : E} (h : ∀ i ∈ s, HasFDerivAt (f i) (L i) p) :
    HasFDerivAt (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, L i) p ∧
    HasFDerivAt (fun x => ∏ i ∈ s, f i x)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j p) • L i) p :=
  ⟨HasFDerivAt.fun_sum h, HasFDerivAt.finsetProd h⟩

theorem finite_regularity {ι : Type*} {s : Finset ι} {f : ι → E → ℝ} {p : E}
    (h : ∀ i ∈ s, ContDiffAt ℝ k (f i) p) :
    ContDiffAt ℝ k (fun x => ∑ i ∈ s, f i x) p ∧
    ContDiffAt ℝ k (fun x => ∏ i ∈ s, f i x) p := by
  refine ⟨ContDiffAt.sum h, ?_⟩
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffAt_const (𝕜 := ℝ) (c := (1 : ℝ)) (n := k) (x := p))
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem time_sum_product {I : Set ℝ} {f g : ℝ → ℝ} {t a b : ℝ}
    (hf : HasDerivWithinAt f a I t) (hg : HasDerivWithinAt g b I t) :
    HasDerivWithinAt (f + g) (a + b) I t ∧
      HasDerivWithinAt (f * g) (a * g t + f t * b) I t := ⟨hf.add hg, hf.mul hg⟩

/-- The integrand can have arbitrary values at the two endpoints, and the
orientation can be reversed. -/
theorem interval_increment [CompleteSpace E] {f h : ℝ → E} {a b : ℝ}
    (hf : ContDiffOn ℝ 1 f (uIcc a b)) (hh : EqOn h (deriv f) (uIoo a b)) :
    (∫ t in a..b, h t) = f b - f a := by
  rw [intervalIntegral.integral_congr_uIoo hh]
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hf
    exact intervalIntegral.integral_deriv_of_contDiffOn_Icc hf hab
  · rw [uIcc_of_ge hba] at hf
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_deriv_of_contDiffOn_Icc hf hba,
      neg_sub]

theorem mean_value {f : E → F} {s : Set E} {b : ℝ} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) (hd : ∀ x ∈ s, ‖fderiv ℝ f x‖ ≤ b)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) : ‖f y - f x‖ ≤ b * ‖y - x‖ :=
  hs.norm_image_sub_le_of_norm_fderiv_le hf hd hx hy

end Curvature.GeometryBackground
