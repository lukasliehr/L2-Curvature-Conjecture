import Curvature.Green.MaximumPrinciple
import Curvature.LeafHessian.Frame
import Curvature.LowReference.LowEstimates

/-!
# The low fields of a slab from the low estimates

For Definition `st:fd179-1:low`. The fields (a) and (b) contain the bounds (LB1) and (LB3) of
`st:universal-order:setting` with three times the constant, and field (c) contains the scalar
inputs of the spatial recovery. A smooth function satisfies its own weak leaf equation.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.LowReference

open Connection (Setting)
open Harmonic (X laplacian volumeMeasure)
open LeafInverse (LeafEquation leafEquation_scalar)
open Recovery

section Leaf

variable {b : BilinearField 𝓘(ℝ,X) X} {hb : IsRiemannian 𝓘(ℝ,X) b} {F : LeafInverse.Frame b}
  {K : ℝ}

theorem classical_equation {u : X → ℝ} (hu : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ u) :
    LeafEquation F hb 0 (mvfderiv 𝓘(ℝ,X) u) (laplacian hb u) 0 := by
  refine (leafEquation_scalar F hb 0 _ _).mpr fun φ hφ => ?_
  have h := (Green.MaximumPrinciple.parts hb hu hφ).2
  rw [← neg_eq_iff_eq_neg.mpr h]
  exact congrArg Neg.neg (integral_congr_ae (.of_forall fun x => mul_comm _ _))

/-- The scalar inputs of the spatial recovery on a leaf. -/
theorem LeafEstimates.inputs (h : LeafEstimates hb F K) : SpatialInputs hb F K where
  sobolev := h.sobolev
  second_low := h.bounds.second
  second_two := h.second
  energy _ hu h₆ h₂ hf := h.energy _ _ _ (LeafHessian.classical_differential hb hu) h₆ h₂ hf
    (classical_equation hu)
  gradient _ hu h₆ h₂ hf hf' := h.gradient _ _ _ (LeafHessian.classical_differential hb hu) h₆ h₂
    hf (classical_equation hu) hf'

end Leaf

section Sums

variable (x₀ x₁ k₃ k₆ r A₂ A₃ A₆ f c₄ c₆ a₂ a₃ a₆ a₀ y₀ y₁ n₂ n₀ m₂ m₃ : ℝ≥0∞)

private theorem connection_sum : A₂ + A₆ + (c₄ + c₆) + (a₃ + a₆) + (k₃ + k₆) ≤
    x₀ + x₁ + (k₃ + k₆) + r + (A₂ + (A₃ + A₆)) + f + (c₄ + c₆) + (a₂ + (a₃ + (a₆ + a₀))) +
      y₀ + y₁ + (n₂ + n₀) + (m₂ + m₃) :=
  le_self_add.trans_eq (b := A₂ + A₆ + (c₄ + c₆) + (a₃ + a₆) + (k₃ + k₆) +
    (x₀ + x₁ + r + A₃ + f + a₂ + a₀ + y₀ + y₁ + n₂ + n₀ + m₂ + m₃)) (by ring)

private theorem energy_sum : r + f ≤
    x₀ + x₁ + (k₃ + k₆) + r + (A₂ + (A₃ + A₆)) + f + (c₄ + c₆) + (a₂ + (a₃ + (a₆ + a₀))) +
      y₀ + y₁ + (n₂ + n₀) + (m₂ + m₃) :=
  le_self_add.trans_eq (b := r + f + (x₀ + x₁ + k₃ + k₆ + A₂ + A₃ + A₆ + c₄ + c₆ + a₂ + a₃ + a₆ +
    a₀ + y₀ + y₁ + n₂ + n₀ + m₂ + m₃)) (by ring)

private theorem acceleration_sum : a₀ ≤
    x₀ + x₁ + (k₃ + k₆) + r + (A₂ + (A₃ + A₆)) + f + (c₄ + c₆) + (a₂ + (a₃ + (a₆ + a₀))) +
      y₀ + y₁ + (n₂ + n₀) + (m₂ + m₃) :=
  le_self_add.trans_eq (b := a₀ + (x₀ + x₁ + k₃ + k₆ + r + f + A₂ + A₃ + A₆ + c₄ + c₆ + a₂ + a₃ +
    a₆ + y₀ + y₁ + n₂ + n₀ + m₂ + m₃)) (by ring)

end Sums

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S K η : ℝ} {P : FramedProduct C 0 S 2} {B : Cartan.Potential I M}
  {Φ : FaceFamily I g t} {κ : Type*} [Fintype κ]

/-- The norms on the cut `[0,S]` are those of the product. -/
theorem whole_mixed (P : FramedProduct C 0 S 2) (q p : ℝ≥0∞) (U : M → κ → ℝ) :
    (P.slab.over (whole P)).mixed q p U = P.slab.leaves.mixed q p U := by
  rw [Leaves.mixed_cut,show (Subtype.val ⁻¹' (whole P).interval.carrier : Set P.J) = univ from
    eq_univ_of_forall fun s => s.property,Measure.restrict_univ]
  rfl

theorem full_le (P : FramedProduct C 0 S 2) (U : M → κ → ℝ) (s : P.J) :
    P.slab.leaves.slice 2 (grad C U) s ≤ P.slab.leaves.slice 2 (full C U) s ∧
      P.slab.leaves.slice 2 (time C U) s ≤ P.slab.leaves.slice 2 (full C U) s := by
  have hs (p : M) : DivCurl.arrayNorm (grad C U p) ≤ DivCurl.arrayNorm (full C U p) ∧
      DivCurl.arrayNorm (time C U p) ≤ DivCurl.arrayNorm (full C U p) := by
    have h := full_sq C (U := U) p
    constructor <;> refine le_of_sq_le_sq ?_ (DivCurl.arrayNorm_nonneg _) <;> rw [h] <;> simp only
      [le_add_iff_nonneg_left, le_add_iff_nonneg_right] <;> positivity
  constructor <;> refine eLpNorm_mono_real fun x => ?_ <;>
    rw [Real.norm_of_nonneg (DivCurl.arrayNorm_nonneg _)]
  exacts [(hs _).1,(hs _).2]

namespace LowEstimates

variable (h : LowEstimates P B Φ K η)

include h

private theorem scale : ENNReal.ofReal (K * η ^ 2) ≤ ENNReal.ofReal (K * η) ∧
    ENNReal.ofReal (K * η) + ENNReal.ofReal (K * η) + ENNReal.ofReal (K * η) =
      ENNReal.ofReal (3 * K * η) := by
  have hK : 0 ≤ K := zero_le_one.trans h.one_le
  have h₀ : 0 ≤ K * η := mul_nonneg hK h.positive.le
  refine ⟨ENNReal.ofReal_le_ofReal ?_,?_⟩
  · nlinarith [h.small,h.positive.le]
  · rw [← ENNReal.ofReal_add h₀ h₀,← ENNReal.ofReal_add (by positivity) h₀]
    ring_nf

/-- The leaf bounds (LB1). -/
theorem leafBounds : P.slab.LeafBounds B (3 * K) η := by
  obtain ⟨h₂,h₃⟩ := h.scale
  have h₁ : ENNReal.ofReal (K * η) ≤ ENNReal.ofReal (3 * K * η) :=
    h₃ ▸ le_add_self
  have hl := h.product.leaf
  have ht := h.product.temporal
  have hw := h.wave.leaf
  have he := h.wave.error
  simp only [Leaves.meet,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    at hl ht hw he
  constructor <;> intro s <;>
    simp only [Leaves.meet,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  · exact (connection_sum ..).trans ((hl s).trans h₁)
  · have hr := (energy_sum ..).trans (hl s)
    rw [← h₃]
    refine le_trans (le_of_eq ?_) (add_le_add (add_le_add ((add_le_add le_rfl
      (full_le P _ s).1).trans hr) ((full_le P _ s).2.trans (le_add_self.trans hr))) (hw s))
    ring
  · refine (le_self_add.trans (he s)).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_nonneg (zero_le_one.trans h.one_le) (sq_nonneg η)]
  · exact ((le_add_self.trans (le_add_self.trans le_self_add)).trans (ht s)).trans (h₂.trans h₁)
  · exact (acceleration_sum ..).trans ((hl s).trans h₁)

/-- The mixed bounds (LB3). -/
theorem timeBounds : P.slab.TimeBounds B (3 * K) η := by
  obtain ⟨h₂,h₃⟩ := h.scale
  have hs : P.slab.leaves.mixed 2 7 (grad C (matrices B.B)) = P.slab.sizeS (whole P) B 0 := by
    rw [FramedSlab.sizeS,whole_mixed]
    refine congrArg (eLpNorm · 2 _) (funext fun s => congrArg (eLpNorm · 7 _) (funext fun x => ?_))
    exact (jet_one C _).symm
  constructor
  · rw [hs,← h₃]
    refine le_trans (add_le_add ((le_self_add.trans (le_self_add.trans h.product.mixed)).trans h₂)
      (le_add_self.trans h.wave.energy)) le_self_add
  · have hk := le_self_add.trans (le_self_add.trans h.wave.wave)
    rw [FramedSlab.sizeK,whole_mixed] at hk
    refine hk.trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_nonneg (zero_le_one.trans h.one_le) (sq_nonneg η)]

end LowEstimates

end Curvature.LowReference
