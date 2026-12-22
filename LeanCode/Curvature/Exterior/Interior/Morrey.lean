import Curvature.Exterior.Interior.Morrey.Field
import Curvature.Harmonic.Exterior.Low.Arrays
import Curvature.Sobolev.HomogeneousConvolution.LowerDerivative

/-!
# First-order Hölder control on the inner ball

Lemma 70.10 (`st:fd094-1:schauder-step`). The derivative of the
gradient is the full ordered Hessian. Apply the same ball estimate
at orders zero and one and then sum in the Cartesian convention of
`Extension.Classical.holderNorm`.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Interior

open Extension.Ball.Density (D₁ D₂)
open Extension.Classical (classicalPartial holderNorm holderSeminorm)
open Harmonic.ExteriorChart (first_smooth first_first)
open Weighted (JetIndex degree)

def morreyConstant (r p : ℝ) :=
  2 * (Fintype.card (JetIndex 1) : ℝ) * morreyFieldCost r p

variable {r p : ℝ} {u : Space → ℝ}

theorem morreyConstant_pos (hr : 0 < r) (_hp : p = 6 ∨ p = 12) : 0 < morreyConstant r p := by
  have hc : 0 < Fintype.card (JetIndex 1) := Fintype.card_pos_iff.mpr ⟨Weighted.zeroIndex 1⟩
  exact mul_pos (mul_pos two_pos (by exact_mod_cast hc)) (morreyFieldCost_pos hr p)

private theorem partial_control {α : ℝ} {B : ℝ≥0∞}
    (h₀ : (∀ x ∈ O r, ‖u x‖ₑ ≤ B) ∧ holderSeminorm (O r) α u ≤ B)
    (h₁ : (∀ x ∈ O r, ‖D₁ u x‖ₑ ≤ B) ∧ holderSeminorm (O r) α (D₁ u) ≤ B)
    (β : JetIndex 1) :
    (⨆ x ∈ O r, ‖classicalPartial β.val u x‖ₑ) ≤ B ∧
      holderSeminorm (O r) α (classicalPartial β.val u) ≤ B := by
  by_cases hb : degree β.val = 0
  · rw [classicalPartial,Weighted.degree_eq_zero.mp hb,Sobolev.coordinateDirections_zero,
      Sobolev.directional]
    exact ⟨iSup₂_le h₀.1,h₀.2⟩
  have hb' : degree β.val = 1 := by
    have := Weighted.mem_indices.mp β.property
    omega
  obtain ⟨i,hi⟩ := Extension.Radial.Dyadic.axis_of_length_one (γ := β.val) hb'
  have he : classicalPartial β.val u = (fun x => D₁ u x i) := by
    rw [classicalPartial,hi]
    rfl
  rw [he]
  refine ⟨iSup₂_le fun x hx => (PiLp.enorm_apply_le (D₁ u x) i).trans (h₁.1 x hx),?_⟩
  apply le_trans _ h₁.2
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun hxy =>
    le_iSup₂_of_le x hx (le_iSup₂_of_le y hy (le_iSup_of_le hxy ?_))
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (PiLp.norm_apply_le (D₁ u x - D₁ u y) i) (Real.rpow_nonneg (norm_nonneg _) _))

theorem morrey_bound_enorm (hr : 0 < r) (hp : p = 6 ∨ p = 12)
    (hu : ContDiffOn ℝ ∞ u (O r))
    (h₀ : MemLp u (ENNReal.ofReal p) (μ r))
    (h₁ : MemLp (D₁ u) (ENNReal.ofReal p) (μ r))
    (h₂ : MemLp (D₂ u) (ENNReal.ofReal p) (μ r)) :
    holderNorm (O r) 1 (1 - 3/p) u ≤ ENNReal.ofReal (morreyConstant r p) *
      (eLpNorm u (ENNReal.ofReal p) (μ r) + eLpNorm (D₁ u) (ENNReal.ofReal p) (μ r) +
        eLpNorm (D₂ u) (ENNReal.ofReal p) (μ r)) := by
  have hp' : (3:ℝ) < p := by rcases hp with rfl | rfl <;> norm_num
  let T := eLpNorm u (ENNReal.ofReal p) (μ r) + eLpNorm (D₁ u) (ENNReal.ofReal p) (μ r) +
    eLpNorm (D₂ u) (ENNReal.ofReal p) (μ r)
  let Ω : Weighted.Region := ⟨O r,isOpen_ball⟩
  have h : ContDiffOn ℝ ∞ u Ω := hu
  have he : D₁ (D₁ u) =ᵐ[μ r] D₂ u :=
    (ae_restrict_mem measurableSet_ball).mono fun _ hx => first_first h hx
  have hv := morrey_field (W := T) hr hp' hu h₀ h₁ le_self_add
  have hg := morrey_field (W := T) hr hp' (first_smooth h) h₁ (h₂.ae_eq he.symm)
    (by rw [eLpNorm_congr_ae he]; exact add_le_add_left le_add_self _)
  have hb := partial_control hv hg
  have hc := morreyFieldCost_pos hr p
  rw [holderNorm,morreyConstant,two_mul,add_mul,ENNReal.ofReal_add (by positivity)
    (by positivity),ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,add_mul,mul_assoc]
  apply add_le_add
  · rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
    exact Finset.sum_le_sum fun β _ => (hb β).1
  · apply le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
    exact Finset.sum_le_sum fun β _ => (hb β).2

/-- Real right hand side for the interior estimate. The three
membership proofs justify all conversions to real norms. -/
theorem morrey_bound (hr : 0 < r) (hp : p = 6 ∨ p = 12)
    (hu : ContDiffOn ℝ ∞ u (O r))
    (h₀ : MemLp u (ENNReal.ofReal p) (μ r))
    (h₁ : MemLp (D₁ u) (ENNReal.ofReal p) (μ r))
    (h₂ : MemLp (D₂ u) (ENNReal.ofReal p) (μ r)) :
    holderNorm (O r) 1 (1 - 3/p) u ≤ ENNReal.ofReal (morreyConstant r p *
      (U r p u + (eLpNorm (D₁ u) (ENNReal.ofReal p) (μ r)).toReal +
        (eLpNorm (D₂ u) (ENNReal.ofReal p) (μ r)).toReal)) := by
  rw [U,ENNReal.ofReal_mul (morreyConstant_pos hr hp).le,
    ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
    ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal h₀.2.ne,ENNReal.ofReal_toReal h₁.2.ne,ENNReal.ofReal_toReal h₂.2.ne]
  exact morrey_bound_enorm hr hp hu h₀ h₁ h₂

end Curvature.Exterior.Interior
