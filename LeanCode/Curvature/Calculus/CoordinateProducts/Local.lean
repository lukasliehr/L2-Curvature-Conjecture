import Curvature.Calculus.CoordinateProducts.Leibniz
import Curvature.Measure.CompactIntegrals

/-!
# Local coordinate derivatives and integration against tests

Lemma 14.3 (`st:fm014-1:calculus`). A word can be evaluated in
any order. Integration by parts needs compact support only on the
test function and holds in any finite dimension.
-/

open Filter MeasureTheory Set
noncomputable section

namespace Curvature.CoordinateProducts
open Sobolev Mixed

variable {d m : ℕ} {U : Set (Domain d)} {α : MultiIndex d}
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem permute {f : Domain d → E} (hU : IsOpen U) (hf : ContDiffOn ℝ m f U)
    (hα : (∑ j, α j) ≤ m) {l : List (Fin d)} (hl : (word α).Perm l) :
    EqOn (derivs axis α f) (directional (l.map axis) f) U := by
  refine directional_perm hU hf ?_ (hl.map axis)
  rwa [(coordinateDirections_perm (word α)).length_eq,multiplicity_word,coordinateDirections_length]

theorem local_calculus {f : Domain d → E} {g : Domain d → F}
    (B : E →L[ℝ] F →L[ℝ] G) (hU : IsOpen U) (hf : ContDiffOn ℝ m f U)
    (hg : ContDiffOn ℝ m g U) (hα : (∑ j, α j) ≤ m) :
    ContDiffOn ℝ m (fun y => B (f y) (g y)) U ∧
    EqOn (derivs axis α (fun y => B (f y) (g y))) (fun x =>
      ∑ β ∈ subindices α, binomial α β • B (derivs axis β f x) (derivs axis (α-β) g x)) U :=
  ⟨(B.contDiff.comp_contDiffOn hf).clm_apply hg, bilinear B hU hf hg hα⟩

theorem test_parts {f g : Domain d → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (i : Fin d) :
    Integrable (fun x => f x * fderiv ℝ g x (axis i)) ∧
    Integrable (fun x => fderiv ℝ f x (axis i) * g x) ∧
    (∫ x, f x * fderiv ℝ g x (axis i)) = -∫ x, fderiv ℝ f x (axis i) * g x := by
  have hi : Integrable (fun x => f x * fderiv ℝ g x (axis i)) := (hf.continuous.mul
    ((hg.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := axis i))))
    |>.integrable_of_hasCompactSupport (μ := volume) ((hc.fderiv_apply ℝ _).mul_left)
  have hj : Integrable (fun x => fderiv ℝ f x (axis i) * g x) := (((hf.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := axis i))).mul
    hg.continuous).integrable_of_hasCompactSupport (μ := volume) hc.mul_left
  refine ⟨hi,hj,?_⟩
  have hz := compact_coordinate_integral isOpen_univ
    (show IsCompact (tsupport (f*g)) from hc.mul_left) (subset_univ _)
    (hf.mul hg).contDiffOn (fun x hx => image_eq_zero_of_notMem_tsupport (f := f*g) hx.2) i
  have he (x : Domain d) : fderiv ℝ (f*g) x (axis i) =
      f x * fderiv ℝ g x (axis i) + fderiv ℝ f x (axis i) * g x := by
    rw [fderiv_mul (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]
    simp [mul_comm]
  apply eq_neg_of_add_eq_zero_left
  rw [← integral_add hi hj]
  rw [setIntegral_univ] at hz
  exact (integral_congr_ae (.of_forall fun x => (he x).symm)).trans hz

end Curvature.CoordinateProducts
