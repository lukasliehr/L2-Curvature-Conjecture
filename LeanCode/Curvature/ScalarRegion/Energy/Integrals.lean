import Curvature.ScalarRegion.ClosedCuts
import Curvature.Measure.Holder

/-!
# L² of a scalar square sum

Lemma 124.7 (`st:fm187-1:cut-energy`). The extended norm is used
before finiteness. Compactness gives a finite norm for each fixed face,
including faces of zero volume.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion.Energy
open Bel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} {a b : ℝ≥0∞} {B : ℝ}

def rootSize (μ : Measure X) (f : X → ℝ) :=
  eLpNorm (fun x => Real.sqrt (f x)) 2 μ

theorem mem_root {f : X → ℝ} (hf : Integrable f μ) (hn : ∀ᵐ x ∂μ, 0 ≤ f x) :
    MemLp (fun x => Real.sqrt (f x)) 2 μ := by
  apply (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)).mpr
  exact hf.congr (hn.mono fun _ hx => (Real.sq_sqrt hx).symm)

theorem root_eq (hf : Integrable f μ) (hn : ∀ᵐ x ∂μ, 0 ≤ f x) :
    rootSize μ f < ⊤ ∧ (rootSize μ f).toReal ^ 2 = ∫ x, f x ∂μ := by
  have he : (fun x => ‖Real.sqrt (f x)‖ ^ 2) =ᵐ[μ] f := hn.mono fun x hx => by
    dsimp only
    rw [Real.norm_eq_abs,sq_abs,Real.sq_sqrt hx]
  have hm := mem_root hf hn
  refine ⟨hm.eLpNorm_lt_top,?_⟩
  rw [rootSize,hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by finiteness),
    ENNReal.toReal_ofNat]
  simp_rw [Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity),← one_div,← Real.sqrt_eq_rpow,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),integral_congr_ae he]

theorem root_product (hf : Integrable f μ) (hn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hg : Integrable g μ) (hm : ∀ᵐ x ∂μ, 0 ≤ g x) :
    Integrable (fun x => Real.sqrt (f x) * Real.sqrt (g x)) μ ∧
      (∫ x, Real.sqrt (f x) * Real.sqrt (g x) ∂μ) ≤
        (rootSize μ f).toReal * (rootSize μ g).toReal := by
  have h₁ := mem_root hf hn
  have h₂ := mem_root hg hm
  obtain ⟨_,hb,_⟩ := holder_norm_mul_norm (r := 1) (by rw [inv_one]; exact ENNReal.inv_two_add_inv_two) h₁ h₂
  have hi : Integrable (fun x => Real.sqrt (f x) * Real.sqrt (g x)) μ := h₁.integrable_mul h₂
  refine ⟨hi,?_⟩
  have hh := ENNReal.toReal_mono (ENNReal.mul_lt_top h₁.2 h₂.2).ne hb
  rw [ENNReal.toReal_mul, eLpNorm_one_eq_lintegral_enorm] at hh
  simp only [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hh
  rw [← integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable] at hh
  simpa only [rootSize,
    Real.norm_of_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] using hh

theorem of_sq (ha : a < ⊤) (hs : a.toReal ^ 2 ≤ B) :
    a ≤ ENNReal.ofReal (Real.sqrt B) :=
  (ENNReal.le_ofReal_iff_toReal_le ha.ne (Real.sqrt_nonneg _)).mpr (Real.le_sqrt_of_sq_le hs)

theorem to_sq (hb : 0 ≤ B) (h : a ≤ ENNReal.ofReal (Real.sqrt B)) :
    a < ⊤ ∧ a.toReal ^ 2 ≤ B := by
  refine ⟨h.trans_lt ENNReal.ofReal_lt_top,?_⟩
  exact (pow_le_pow_left₀ ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) h) 2).trans_eq (Real.sq_sqrt hb)

theorem dot_bound {K : Type*} [Fintype K] (x y : K → ℝ) :
    |∑ i, x i * y i| ≤ Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ i, y i ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

end Curvature.ScalarRegion.Energy
