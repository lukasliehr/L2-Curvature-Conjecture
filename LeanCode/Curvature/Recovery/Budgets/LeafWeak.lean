import Curvature.LeafInverse.Sobolev.Result
import Curvature.Optical.Lapse.Leaf.Norms
import Curvature.Recovery.FramedProduct

/-!
# The scalar Sobolev premises on a leaf

For Lemma `st:fd179-1:leaf`. The premises of `st:fd176-1:product` concern scalars with a weak
gradient in the coordinate `x`. In the Cartesian chart the components of the covector field
`∑ D_i dx^i` are those of `D`. The potential estimate and the supremum estimate on `ℝ³` therefore
give both inequalities for every metric with `Λ⁻¹ ≤ g ≤ Λ`. The constant of normalization vanishes,
since the scalar has some finite norm.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery.Budgets

open GlobalChart (metric)
open Green (Covector)
open Harmonic (X volumeMeasure)
open LeafInverse
open MetricWeights (Comparable)
open Optical.Lapse (cartesian cartesian_metric)
open Sobolev (HasWeakGradient axis)

variable {b : BilinearField 𝓘(ℝ,X) X} {Λ : ℝ}

/-- The covector field `∑ D_i dx^i`. -/
def coordinateField (D : X → X) : Covector X := fun x => (innerSL ℝ (D x) : X →L[ℝ] ℝ)

/-- The components in the Cartesian chart. -/
theorem coords_coordinateField (D : X → X) : coords cartesian (coordinateField D) = D := by
  funext x
  ext i
  have h : mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (id : X → X) x = ContinuousLinearMap.id ℝ X := mfderiv_id
  have h₁ : coords cartesian (coordinateField D) x i = (innerSL ℝ (D x) : X →L[ℝ] ℝ)
      (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (id : X → X) x (axis i)) := rfl
  rw [h₁,h]
  change inner ℝ (D x) (EuclideanSpace.single i (1:ℝ)) = D x i
  rw [EuclideanSpace.inner_single_right]
  simp

theorem cartesian_comparable (hc : Comparable b Λ) : Comparable (metric b cartesian) Λ :=
  (cartesian_metric b).symm ▸ hc

section Weak

variable (hb : IsRiemannian 𝓘(ℝ,X) b) (hΛ : 1 ≤ Λ) (hc : Comparable b Λ) {w : X → ℝ} {D : X → X}
include hΛ hc

/-- The norms of a weak gradient for `dx` and on the leaf. -/
theorem weakGradient_mem (h : HasWeakGradient ⊤ w D) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hD : MemLp (gradientLength b D) p (volumeMeasure hb)) :
    MemLp D p volume ∧ eLpNorm D p volume ≤
      ENNReal.ofReal (Λ^2) * eLpNorm (gradientLength b D) p (volumeMeasure hb) := by
  have hm : AEStronglyMeasurable (coords cartesian (coordinateField D)) volume := by
    rw [coords_coordinateField]
    exact (weak_integrable h).aestronglyMeasurable
  have h₁ := coords_mem cartesian hb hΛ (cartesian_comparable hc) hp hm hD
  have h₂ := (coords_norms cartesian hb hΛ (cartesian_comparable hc) (coordinateField D) hp).1
  rw [coords_coordinateField] at h₁ h₂
  exact ⟨h₁,h₂⟩

/-- The embedding of the homogeneous class into `L⁶` for scalars with some finite norm. -/
theorem weak_embedding (h : HasWeakGradient ⊤ w D) {s : ℝ≥0∞} (hs : 1 ≤ s) (ht : s ≠ ⊤)
    (hm : MemLp w s (volumeMeasure hb))
    (hD : MemLp (gradientLength b D) 2 (volumeMeasure hb)) :
    eLpNorm w 6 (volumeMeasure hb) ≤
      ENNReal.ofReal (leafCost Λ) * eLpNorm (gradientLength b D) 2 (volumeMeasure hb) := by
  have hc' := cartesian_comparable hc
  have e₂ : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have e₆ : ENNReal.ofReal 6 = 6 := ENNReal.ofReal_ofNat 6
  have hl := zero_lt_one.trans_le hΛ
  obtain ⟨hG,hn⟩ := weakGradient_mem hb hΛ hc h (p := 2) (by norm_num) hD
  obtain ⟨c,hw,hk⟩ := normalized (p := 2) (by norm_num) (by norm_num) h (by rwa [e₂])
  rw [gain_values.1,e₆] at hw
  rw [gain_values.1,e₂,e₆] at hk
  have hv : MemLp w s volume := (mem_chart_iff cartesian hΛ hc' hs).mp hm
  have h₀ : c = 0 :=
    constant_zero (zero_lt_one.trans_le hs).ne' ht (by norm_num) (by norm_num) hv hw
  simp only [h₀,sub_zero] at hk
  have h₆ : eLpNorm w 6 (volumeMeasure hb) ≤ ENNReal.ofReal (Λ^2) * eLpNorm w 6 volume :=
    (scalar_norms cartesian hb hΛ hc' w (p := 6) (by norm_num)).2.trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (rpow_le_square hΛ)) _)
  refine (h₆.trans (mul_le_mul_right (hk.trans (mul_le_mul_right hn _)) _)).trans ?_
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (gainCost_nonneg 2))]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  calc Λ^2 * gainCost 2 * Λ^2 = Λ^4 * gainCost 2 := by ring
    _ ≤ Λ^4 * gainSum :=
        mul_le_mul_of_nonneg_left (gainCost_le (Or.inl rfl)) (by positivity)
    _ ≤ leafCost Λ := gain_le hΛ

/-- The supremum of a scalar with a gradient in `L⁶`. -/
theorem weak_supremum (h : HasWeakGradient ⊤ w D) (hm : MemLp w 6 (volumeMeasure hb))
    (hD : MemLp (gradientLength b D) 6 (volumeMeasure hb)) :
    eLpNorm w ⊤ (volumeMeasure hb) ≤ ENNReal.ofReal (leafCost Λ) *
      (eLpNorm w 6 (volumeMeasure hb) + eLpNorm (gradientLength b D) 6 (volumeMeasure hb)) := by
  have hc' := cartesian_comparable hc
  have hn : (1:ℝ≥0∞) ≤ 6 := by norm_num
  have hl := zero_lt_one.trans_le hΛ
  have hq := ENNReal.ofReal_le_ofReal (rpow_le_square hΛ)
  obtain ⟨hG,hd⟩ := weakGradient_mem hb hΛ hc h hn hD
  have hv : MemLp w 6 volume := (mem_chart_iff cartesian hΛ hc' hn).mp hm
  have h₁ : eLpNorm w 6 volume ≤ ENNReal.ofReal (Λ^2) * eLpNorm w 6 (volumeMeasure hb) :=
    (scalar_norms cartesian hb hΛ hc' w hn).1.trans (mul_le_mul_left hq _)
  have h₂ : eLpNorm w ⊤ (volumeMeasure hb) ≤ ENNReal.ofReal (Λ^2) * eLpNorm w ⊤ volume :=
    (scalar_norms cartesian hb hΛ hc' w (p := ⊤) le_top).2.trans (mul_le_mul_left hq _)
  have h₃ : eLpNorm D 6 volume + eLpNorm w 6 volume ≤ ENNReal.ofReal (Λ^2) *
      (eLpNorm w 6 (volumeMeasure hb) + eLpNorm (gradientLength b D) 6 (volumeMeasure hb)) := by
    rw [mul_add]
    exact (add_comm _ _).trans_le (add_le_add h₁ hd)
  have h₄ := (supremum h hv hG).trans (mul_le_mul_right ((mean_le _ _).trans h₃) _)
  refine (h₂.trans (mul_le_mul_right h₄ _)).trans ?_
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) supCost_nonneg)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  calc Λ^2 * supCost * Λ^2 = Λ^4 * supCost := by ring
    _ ≤ leafCost Λ := LeafInverse.sup_le hΛ

/-- The two scalar Sobolev premises of `st:fd176-1:product` on a leaf with `Λ⁻¹ ≤ g ≤ Λ`. -/
theorem weakSobolev_leaf : WeakSobolev hb (leafCost Λ) (leafCost Λ) where
  embedding _ _ h hm hD := hm.elim
    (fun h₂ => weak_embedding hb hΛ hc h.weak (by norm_num) (by norm_num) h₂ hD)
    (fun h₆ => weak_embedding hb hΛ hc h.weak (by norm_num) (by norm_num) h₆ hD)
  bounded _ _ h hm hD := weak_supremum hb hΛ hc h.weak hm hD

end Weak

end Curvature.Recovery.Budgets
