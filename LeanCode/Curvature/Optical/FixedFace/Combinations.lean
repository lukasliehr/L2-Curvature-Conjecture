import Curvature.Optical.FixedFace.Slots
import Curvature.Optical.Lapse.Bounds.Lengths

/-!
# Linear combinations of tensor fields of a plane energy

For `st:fd109-1:energy-projections`. The combined connection of a plane energy is linear in the
field and the length on a section is a norm, so the derivatives of `κ - a_P` and `δ ± a_V` are
bounded by those of the two blocks. The derivatives along the generator and along the sections
are bounded by the three derivatives in the frame of the face.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.FixedFace

open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_sq)
open Lapse (arrayNorm_smul arrayNorm_sum)
open PlaneEnergy (form form_smul)
open Planar (Base strip)
open Sharp (X)
open Sharp.Frame (SlabField Smooth basis)
open Tensor (metricNorm)

variable {K s : ℝ} {H : PlaneEnergy K s} {r : ℕ} {z : Base} {F G : SlabField 0 r}

theorem form_combination (U W : Tensor X 0 r) (c : ℝ) (w : Fin r → X) :
    form (U + c • W) w = form U w + c * form W w := by rw [form_add,form_smul]

private theorem basis_ext {U W : Tensor X 0 r}
    (h : ∀ w : Fin r → Fin 2, form U (basis ∘ w) = form W (basis ∘ w)) : U = W :=
  form_ext fun v => DFunLike.congr_fun (Basis.ext_multilinear (fun _ : Fin r => basis)
    (f := (form U).toMultilinearMap) (g := (form W).toMultilinearMap) h) v

/-- The connection is linear in the field. -/
theorem cov_combination (hf : Smooth s F) (hg : Smooth s G) (c : ℝ) (hz : z ∈ strip s)
    (V : Base) : H.cov (F + c • G) V z = H.cov F V z + c • H.cov G V z := by
  refine basis_ext fun w => ?_
  have h₁ := (smooth_iff.mp hf w).differentiableOn (by simp) z hz
  have h₂ := (smooth_iff.mp hg w).differentiableOn (by simp) z hz
  have he : (fun y => form ((F + c • G) y) (basis ∘ w)) =
      fun y => form (F y) (basis ∘ w) + c * form (G y) (basis ∘ w) :=
    funext fun y => form_combination _ _ _ _
  have hc (v : Fin r → X) : form ((F + c • G) z) v = form (F z) v + c * form (G z) v :=
    form_combination _ _ _ _
  rw [form_combination,cov_basis (hf.add (hg.smul c)) hz,cov_basis hf hz,cov_basis hg hz,he,
    fderivWithin_fun_add (strip_unique H z hz) h₁ (h₂.const_mul c),
    fderivWithin_const_mul (strip_unique H z hz) h₂]
  simp only [hc,add_apply,smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

variable {b : Fin 2 → X} (hb : ∀ i j, (H.P z.1).g z.2 (b i) (b j) = if i = j then 1 else 0)
include hb

/-- The length as the length of the array of entries. -/
theorem norm_array (U : Tensor X 0 r) : metricNorm (H.flat z) U =
    arrayNorm fun w : Fin r → Fin 2 => form U (b ∘ w) := by
  have h₀ : 0 ≤ metricNorm (H.flat z) U := Real.sqrt_nonneg _
  rw [← Real.sqrt_sq h₀,length_basis U hb]
  rfl

theorem norm_combination (U W : Tensor X 0 r) {c : ℝ} (hc : |c| ≤ 1) :
    metricNorm (H.flat z) (U + c • W) ≤
      metricNorm (H.flat z) U + metricNorm (H.flat z) W := by
  simp only [norm_array hb,form_combination]
  refine (arrayNorm_sum _ _).trans (add_le_add le_rfl ?_)
  rw [arrayNorm_smul]
  exact mul_le_of_le_one_left (arrayNorm_nonneg _) hc

/-- The gradient is bounded by the derivatives along the two section vectors of the frame. -/
theorem gradient_le {a : ℝ} (h : ∀ i, metricNorm (H.flat z) (H.cov F (0,b i) z) ≤ a) :
    H.length (H.gradient F) z ≤ 2 * a := by
  have hn (i : Fin 2) : 0 ≤ metricNorm (H.flat z) (H.cov F (0,b i) z) := Real.sqrt_nonneg _
  have ha : 0 ≤ a := (hn 0).trans (h 0)
  refine le_of_sq_le_sq ?_ (mul_nonneg zero_le_two ha)
  rw [length_gradient F hb,Fin.sum_univ_two]
  have h₀ := pow_le_pow_left₀ (hn 0) (h 0) 2
  have h₁ := pow_le_pow_left₀ (hn 1) (h 1) 2
  nlinarith [sq_nonneg a]

end Curvature.Optical.FixedFace
