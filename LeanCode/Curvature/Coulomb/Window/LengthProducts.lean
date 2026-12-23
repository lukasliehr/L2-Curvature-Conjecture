import Curvature.Coulomb.Window.CoordinateValues

/-!
# Lengths of products on a leaf

For Lemma `st:coulomb-restart:remainder`. Pointwise bounds for a linear map acting on the values
of a field and for the product of two one-forms by a bilinear map of their values, and the
Hölder inequality `2 = 3, 6` for the product.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open DivCurl (frame_nonempty)
open Harmonic (X volumeMeasure)
open Elliptic (Form L2Field)

local notation "I" => 𝓘(ℝ, X)

section Pointwise

variable {M V W : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {g : BilinearField I M} (hg : IsRiemannian I g) {i : ℕ}

/-- The length at a point depends only on the value of the field at this point. -/
theorem length_congr {U U' : Field M V i} {x : M} (h : U x = U' x) :
    length hg U x = length hg U' x := by
  obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) x
  refine (sq_eq_sq₀ (length_nonneg hg U x) (length_nonneg hg U' x)).mp ?_
  rw [length, length, Sequence.Bundle.length_sq hg e.property,
    Sequence.Bundle.length_sq hg e.property, h]

end Pointwise

/-- Hölder's inequality `2 = 3, 6`. -/
theorem holder_three_six {M : Type*} [MeasurableSpace M] {μ : Measure M} {p q : M → ℝ}
    (hp : AEStronglyMeasurable p μ) (hq : AEStronglyMeasurable q μ) :
    eLpNorm (fun x => p x * q x) 2 μ ≤ eLpNorm p 3 μ * eLpNorm q 6 μ := by
  haveI : ENNReal.HolderTriple 3 6 2 := ⟨by
    refine (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp ?_
    rw [ENNReal.toReal_add (by simp) (by simp)]
    norm_num⟩
  have h := eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := 6) (r := 2) (f := q) (φ := p) hq hp
  exact h

section Products

variable {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [NormedAddCommGroup V₃]
  [InnerProductSpace ℝ V₃] {g : BilinearField I X} (hg : IsRiemannian I g)

theorem fieldOne_apply (F : X → Form V₁) (x : X) (w : Fin 1 → X) :
    fieldOne F x w = ∑ j, w 0 j • F x j := by
  rw [fieldOne, ofEntries_apply]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun K => ?_
  rw [Fin.prod_univ_one]
  rfl

theorem fieldTwo_apply (D : X → Form (Form V₁)) (x : X) (w : Fin 2 → X) :
    fieldTwo D x w = ∑ i, ∑ j, (w 0 i * w 1 j) • D x i j := by
  rw [fieldTwo, ofEntries_apply, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finTwoArrowEquiv (Fin 3)) _ _ fun K => ?_
  rw [Fin.prod_univ_two]
  rfl

/-- The length of the product of two one-forms. -/
theorem length_product (β : V₁ →L[ℝ] V₂ →L[ℝ] V₃) {c : ℝ} (hc : 0 ≤ c)
    (hβ : ∀ a b, ‖β a b‖ ≤ c * ‖a‖ * ‖b‖) (G : X → Form V₁) (F : X → Form V₂)
    (D : X → Form (Form V₃)) (x : X) (hD : ∀ i j, D x i j = β (G x i) (F x j)) :
    length hg (fieldTwo D) x ≤ c * (length hg (fieldOne G) x * length hg (fieldOne F) x) := by
  obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) x
  have hp := mul_nonneg (length_nonneg hg (fieldOne G) x) (length_nonneg hg (fieldOne F) x)
  have he (w : Fin 2 → X) : fieldTwo D x w =
      β (fieldOne G x fun _ => w 0) (fieldOne F x fun _ => w 1) := by
    rw [fieldTwo_apply, fieldOne_apply, fieldOne_apply, show β (∑ i, w 0 i • G x i) =
      ∑ i, w 0 i • β (G x i) by simp only [map_sum, map_smul], _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.smul_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hD, map_smul, smul_smul]
  refine le_of_sq_le_sq ?_ (mul_nonneg hc hp)
  rw [mul_pow, mul_pow, length, length, length, Sequence.Bundle.length_sq hg e.property,
    Sequence.Bundle.length_sq hg e.property, Sequence.Bundle.length_sq hg e.property,
    Finset.sum_mul_sum, Finset.mul_sum]
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (((finTwoArrowEquiv Spatial).trans
    ((Equiv.funUnique (Fin 1) Spatial).symm.prodCongr (Equiv.funUnique (Fin 1) Spatial).symm)))
      _ (fun p : (Fin 1 → Spatial) × (Fin 1 → Spatial) => ‖β (fieldOne G x (e.val ∘ p.1))
        (fieldOne F x (e.val ∘ p.2))‖ ^ 2) fun a => ?_).trans_le
          (Finset.sum_le_sum fun p _ => ?_)
  · exact congrArg (fun y : V₃ => ‖y‖ ^ 2) (he (e.val ∘ a))
  · rw [← mul_pow, ← mul_pow, ← mul_assoc]
    exact pow_le_pow_left₀ (norm_nonneg _) (hβ _ _) 2

/-- Hölder's inequality for the product. -/
theorem size_product (β : V₁ →L[ℝ] V₂ →L[ℝ] V₃) {c : ℝ} (hc : 0 ≤ c)
    (hβ : ∀ a b, ‖β a b‖ ≤ c * ‖a‖ * ‖b‖) {G : X → Form V₁} {F : X → Form V₂}
    (hG : Mem hg 3 (fieldOne G)) (hF : Mem hg 6 (fieldOne F))
    {D : X → Form (Form V₃)} (hD : ∀ᵐ x, ∀ i j, D x i j = β (G x i) (F x j)) :
    size hg 2 (fieldTwo D) ≤ c * (size hg 3 (fieldOne G) * size hg 6 (fieldOne F)) := by
  have h₁ : eLpNorm (length hg (fieldTwo D)) 2 (volumeMeasure hg) ≤ ENNReal.ofReal c *
      eLpNorm (fun x => length hg (fieldOne G) x * length hg (fieldOne F) x) 2
        (volumeMeasure hg) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2
    filter_upwards [(ae_density hg).mpr hD] with x hx
    rw [Real.norm_of_nonneg (length_nonneg hg _ x), Real.norm_of_nonneg
      (mul_nonneg (length_nonneg hg _ x) (length_nonneg hg _ x))]
    exact length_product hg β hc hβ G F D x hx
  have h₂ : eLpNorm (fun x => length hg (fieldOne G) x * length hg (fieldOne F) x) 2
      (volumeMeasure hg) ≤ eLpNorm (length hg (fieldOne G)) 3 (volumeMeasure hg) *
        eLpNorm (length hg (fieldOne F)) 6 (volumeMeasure hg) :=
    holder_three_six hG.memLp.1 hF.memLp.1
  have h₃ := h₁.trans (mul_le_mul_right h₂ _)
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top hG.finite.ne hF.finite.ne)) h₃
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hr

end Products
end Curvature.Coulomb
