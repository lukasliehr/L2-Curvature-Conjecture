import Curvature.Weighted.Products.Pointwise
import Curvature.Weighted.Products.Interpolation
import Curvature.Weighted.Products.Successor
import Curvature.Weighted.Products.Weak

/-!
# Multiplication at orders zero, one and two

The scalar estimates for `sc:weighted:products` (2), (4) and (6).
A single finite maximum implements the common choice of constant.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

namespace Curvature.Weighted
open Sobolev Mixed

def twoOne (δ γ : ℝ) :=
  jetCount 1 * (oneOne (δ - 1) γ + pointConstant δ)

def twoTwo (δ γ : ℝ) :=
  jetCount 2 * (pointConstant δ + (twoOne γ (δ - 1) + twoOne δ (γ - 1)))

def productConstant (δ γ : ℝ) :=
  max (max (oneOne δ γ) (twoOne δ γ)) (twoTwo δ γ)

theorem twoOne_lt_top (δ γ : ℝ) : twoOne δ γ < ⊤ :=
  ENNReal.mul_lt_top (jetCount_lt_top 1)
    (ENNReal.add_lt_top.mpr ⟨oneOne_lt_top _ _, pointConstant_lt_top _⟩)

theorem twoTwo_lt_top (δ γ : ℝ) : twoTwo δ γ < ⊤ :=
  ENNReal.mul_lt_top (jetCount_lt_top 2)
    (ENNReal.add_lt_top.mpr ⟨pointConstant_lt_top _,
      ENNReal.add_lt_top.mpr ⟨twoOne_lt_top _ _, twoOne_lt_top _ _⟩⟩)

theorem productConstant_lt_top (δ γ : ℝ) : productConstant δ γ < ⊤ :=
  max_lt (max_lt (oneOne_lt_top _ _) (twoOne_lt_top _ _)) (twoTwo_lt_top _ _)

variable {𝕜 : Type*} [RCLike 𝕜] {f g : X → 𝕜} {δ γ : ℝ}

theorem MemWeighted.mul_two_zero (hf : MemWeighted ⊤ 2 δ f) (hg : MemL2Weight ⊤ γ g) :
    MemL2Weight ⊤ (δ + γ) (f * g) ∧
      weightedNorm ⊤ 0 (δ + γ) (f * g) ≤
        pointConstant δ * weightedNorm ⊤ 2 δ f * weightedNorm ⊤ 0 γ g := by
  let G := fun x => factor γ 0 x • g x
  have hm : MemLp G 2 volume := by
    rw [← vol_top]
    exact memL2Weight_iff.mp hg
  have he : (fun x => factor (δ + γ) 0 x • (f * g) x) = powWeight (-δ) f * G := by
    change powWeight (exponent (δ + γ) 0) (f * g) = powWeight (-δ) f * powWeight (exponent γ 0) g
    rw [← factor_mul, show exponent (δ + γ) 0 = -δ + exponent γ 0 by unfold exponent; ring]
  have hlim : ∀ᵐ x ∂volume, ‖(powWeight (-δ) f * G) x‖ₑ ≤
      pointConstant δ * weightedNorm ⊤ 2 δ f * ‖G x‖ₑ := by
    filter_upwards [hf.pointwise_ae] with x hx
    rw [Pi.mul_apply, enorm_mul]
    exact mul_le_mul_left hx _
  have hb := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 hm.1 hlim
  have hfm : AEStronglyMeasurable f volume := by
    rw [← vol_top]
    exact hf.1.localL2.aestronglyMeasurable
  have hm' : AEStronglyMeasurable (powWeight (-δ) f) volume :=
    (powWeight_smooth _).continuous.aestronglyMeasurable.smul hfm
  rw [memL2Weight_iff, weightedNorm_zero, weightedNorm_zero, vol_top, he]
  exact ⟨⟨hm'.mul hm.1, hb.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (pointConstant_lt_top _) hf.2) hm.2)⟩, hb⟩

private theorem mul_two_one (hf : MemWeighted ⊤ 2 δ f) (hg : MemWeighted ⊤ 1 γ g) :
    MemWeighted ⊤ 1 (δ + γ) (f * g) ∧
      weightedNorm ⊤ 1 (δ + γ) (f * g) ≤
        twoOne δ γ * weightedNorm ⊤ 2 δ f * weightedNorm ⊤ 1 γ g := by
  have hz := hf.mul_two_zero (hg.of_le (Nat.zero_le _))
  let G (i : Fin 3) := derivative ⊤ (unitIndex i) f * g + f * derivative ⊤ (unitIndex i) g
  let M := (oneOne (δ - 1) γ + pointConstant δ) * weightedNorm ⊤ 2 δ f * weightedNorm ⊤ 1 γ g
  have hG (i : Fin 3) : MemWeighted ⊤ 0 (δ + γ - 1) (G i) ∧
      weightedNorm ⊤ 0 (δ + γ - 1) (G i) ≤ M := by
    have hu := (hf.first_derivative i).mul_one_one hg
    have hv := hf.mul_two_zero (hg.first_derivative i)
    rw [show δ - 1 + γ = δ + γ - 1 by ring] at hu
    rw [show δ + (γ - 1) = δ + γ - 1 by ring] at hv
    have h := hu.1.add_bound hv.1
    refine ⟨h.1, h.2.trans ?_⟩
    unfold M
    rw [add_mul, add_mul]
    exact add_le_add (hu.2.trans (mul_le_mul_left
      (mul_le_mul_right (hf.1.first_bound i δ) _) _))
      (hv.2.trans (mul_le_mul_right (hg.1.first_bound i γ) _))
  have hb : weightedNorm ⊤ 0 (δ + γ) (f * g) ≤ M :=
    hz.2.trans (mul_le_mul' (mul_le_mul_left le_add_self _)
      (weightedNorm_mono_order (Nat.zero_le 1) _ _ _))
  have h := of_weighted_gradient hz.1 (G := G)
    ((hf.1.of_le (show 1 ≤ 2 by decide)).weak_mul hg.1)
    (fun i => (hG i).1) hb (fun i => (hG i).2)
  exact ⟨h.1, h.2.trans_eq (by unfold M twoOne; simp only [mul_assoc])⟩

private theorem mul_two_two (hf : MemWeighted ⊤ 2 δ f) (hg : MemWeighted ⊤ 2 γ g) :
    MemWeighted ⊤ 2 (δ + γ) (f * g) ∧
      weightedNorm ⊤ 2 (δ + γ) (f * g) ≤
        twoTwo δ γ * weightedNorm ⊤ 2 δ f * weightedNorm ⊤ 2 γ g := by
  have hz := hf.mul_two_zero (hg.of_le (Nat.zero_le _))
  let G (i : Fin 3) := derivative ⊤ (unitIndex i) f * g + f * derivative ⊤ (unitIndex i) g
  let M := (pointConstant δ + (twoOne γ (δ - 1) + twoOne δ (γ - 1))) *
    weightedNorm ⊤ 2 δ f * weightedNorm ⊤ 2 γ g
  have hG (i : Fin 3) : MemWeighted ⊤ 1 (δ + γ - 1) (G i) ∧
      weightedNorm ⊤ 1 (δ + γ - 1) (G i) ≤ M := by
    have hu := mul_two_one hg (hf.first_derivative i)
    have hv := mul_two_one hf (hg.first_derivative i)
    rw [show γ + (δ - 1) = δ + γ - 1 by ring, mul_comm g] at hu
    rw [show δ + (γ - 1) = δ + γ - 1 by ring] at hv
    have h := hu.1.add_bound hv.1
    refine ⟨h.1, h.2.trans ?_⟩
    unfold M
    rw [add_mul, add_mul]
    apply le_add_left
    rw [add_mul, add_mul]
    refine add_le_add (hu.2.trans ?_) (hv.2.trans (mul_le_mul_right (hg.1.first_bound i γ) _))
    exact (mul_le_mul_right (hf.1.first_bound i δ) _).trans_eq (by rw [mul_right_comm])
  have hb : weightedNorm ⊤ 0 (δ + γ) (f * g) ≤ M :=
    hz.2.trans (mul_le_mul' (mul_le_mul_left le_self_add _)
      (weightedNorm_mono_order (Nat.zero_le 2) _ _ _))
  have h := of_weighted_gradient hz.1 (G := G)
    ((hf.1.of_le (show 1 ≤ 2 by decide)).weak_mul (hg.1.of_le (by decide)))
    (fun i => (hG i).1) hb (fun i => (hG i).2)
  exact ⟨h.1, h.2.trans_eq (by unfold M twoTwo; simp only [mul_assoc])⟩

/-- Part (4), with the simultaneous constant for all three estimates. -/
theorem MemWeighted.one_mul_one (hf : MemWeighted ⊤ 1 δ f) (hg : MemWeighted ⊤ 1 γ g) :
    MemL2Weight ⊤ (δ + γ) (f * g) ∧
      weightedNorm ⊤ 0 (δ + γ) (f * g) ≤
        productConstant δ γ * weightedNorm ⊤ 1 δ f * weightedNorm ⊤ 1 γ g := by
  obtain ⟨h, hb⟩ := hf.mul_one_one hg
  exact ⟨h, hb.trans (mul_le_mul_left (mul_le_mul_left
    ((le_max_left _ _).trans (le_max_left _ _)) _) _)⟩

/-- Part (6), including the derivative identity for the chosen representatives. -/
theorem MemWeighted.two_mul_one (hf : MemWeighted ⊤ 2 δ f) (hg : MemWeighted ⊤ 1 γ g) :
    MemWeighted ⊤ 1 (δ + γ) (f * g) ∧
      (∀ i : Fin 3, HasWeakDeriv volume ⊤ [axis i] (f * g)
        (derivative ⊤ (unitIndex i) f * g + f * derivative ⊤ (unitIndex i) g)) ∧
      weightedNorm ⊤ 1 (δ + γ) (f * g) ≤
        productConstant δ γ * weightedNorm ⊤ 2 δ f * weightedNorm ⊤ 1 γ g := by
  obtain ⟨h, hb⟩ := mul_two_one hf hg
  exact ⟨h, (hf.1.of_le (by decide : 1 ≤ 2)).weak_mul hg.1,
    hb.trans (mul_le_mul_left (mul_le_mul_left
      ((le_max_right _ _).trans (le_max_left _ _)) _) _)⟩

/-- Part (2), the scalar product bound at order two. -/
theorem MemWeighted.two_mul_two (hf : MemWeighted ⊤ 2 δ f) (hg : MemWeighted ⊤ 2 γ g) :
    MemWeighted ⊤ 2 (δ + γ) (f * g) ∧
      weightedNorm ⊤ 2 (δ + γ) (f * g) ≤
        productConstant δ γ * weightedNorm ⊤ 2 δ f * weightedNorm ⊤ 2 γ g := by
  obtain ⟨h, hb⟩ := mul_two_two hf hg
  exact ⟨h, hb.trans (mul_le_mul_left (mul_le_mul_left (le_max_right _ _) _) _)⟩

end Curvature.Weighted
