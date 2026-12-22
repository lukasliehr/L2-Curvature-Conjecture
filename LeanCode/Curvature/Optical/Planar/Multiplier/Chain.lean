import Curvature.Optical.Planar.Multiplier.Tests

/-!
# Smooth coefficients on a compact range

In `st:fm096-2:leaf-multiplier` the domain of the coefficient may
be a proper open set. Retain the Euclidean square sum in the two
spatial derivative slots. The derivative estimate holds for every
Lebesgue exponent, including infinity.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Planar.Multiplier

open Sharp (X Cutoff)
open Sharp.Fractional (cost)
open Sobolev (classicalGradient axis)
open Initial.PlanarMultipliers (Action)

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

def supNorm (K : Set E) (f : E → V) : ℝ := sSup ((fun y => ‖f y‖) '' K)

omit [NormedSpace ℝ E] [NormedSpace ℝ V] in
theorem le_supNorm {K : Set E} (hK : IsCompact K) {f : E → V} (hf : ContinuousOn f K)
    {x : E} (hx : x ∈ K) : ‖f x‖ ≤ supNorm K f :=
  le_csSup (hK.bddAbove_image hf.norm) (mem_image_of_mem _ hx)

structure Range (W : X → E) (K U : Set E) : Prop where
  smooth : ContDiff ℝ ∞ W
  image : ∀ x, W x ∈ K
  compact : IsCompact K
  subset : K ⊆ U
  isOpen : IsOpen U

namespace Range

variable {W : X → E} {K U : Set E} {Φ : E → V}
    (h : Range W K U) (hΦ : ContDiffOn ℝ ∞ Φ U)

include h hΦ

theorem composition : ContDiff ℝ ∞ (Φ ∘ W) :=
  contDiffOn_univ.mp (hΦ.comp h.smooth.contDiffOn fun x _ => h.subset (h.image x))

theorem bound (x : X) : ‖Φ (W x)‖ ≤ supNorm K Φ :=
  le_supNorm h.compact (hΦ.continuousOn.mono h.subset) (h.image x)

theorem derivative_bound (x : X) : ‖fderiv ℝ Φ (W x)‖ ≤ supNorm K (fderiv ℝ Φ) :=
  le_supNorm h.compact
    ((hΦ.continuousOn_fderiv_of_isOpen h.isOpen (by simp)).mono h.subset) (h.image x)

theorem derivative_nonneg : 0 ≤ supNorm K (fderiv ℝ Φ) :=
  (norm_nonneg _).trans (h.derivative_bound hΦ 0)

theorem gradient_apply (x : X) (i : Fin 2) :
    classicalGradient (Φ ∘ W) x i = fderiv ℝ Φ (W x) (classicalGradient W x i) := by
  have hd := (hΦ.contDiffAt (h.isOpen.mem_nhds (h.subset (h.image x)))).differentiableAt (by simp)
  change fderiv ℝ (Φ ∘ W) x (axis i) = _
  rw [fderiv_comp _ hd (h.smooth.differentiable (by simp) _)]
  rfl

theorem gradient_le (x : X) :
    ‖classicalGradient (Φ ∘ W) x‖ ≤ supNorm K (fderiv ℝ Φ) * ‖classicalGradient W x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (h.derivative_nonneg hΦ) (norm_nonneg _))
  rw [mul_pow,Sobolev.gradient_norm_sq,Sobolev.gradient_norm_sq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [h.gradient_apply hΦ,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ Φ (W x)).le_of_opNorm_le
    (h.derivative_bound hΦ x) _) 2

theorem gradient_lp (p : ℝ≥0∞) :
    eLpNorm (classicalGradient (Φ ∘ W)) p volume ≤
      ENNReal.ofReal (supNorm K (fderiv ℝ Φ)) * eLpNorm (classicalGradient W) p volume :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall (h.gradient_le hΦ)) p

theorem gradient_mem {p : ℝ≥0∞} (hW : MemLp (classicalGradient W) p volume) :
    MemLp (classicalGradient (Φ ∘ W)) p volume :=
  ⟨(Sobolev.classicalGradient_continuous ((h.composition hΦ).of_le (by simp))).aestronglyMeasurable,
    (h.gradient_lp hΦ p).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW.2)⟩

end Range

def size (K : Set E) (Φ : E → ℝ) (W : X → E) :=
  supNorm K Φ + supNorm K (fderiv ℝ Φ) * (eLpNorm (classicalGradient W) 2 volume).toReal

namespace Range

variable {W : X → E} {K U : Set E} {Φ : E → ℝ}
    (h : Range W K U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hW : MemLp (classicalGradient W) 2 volume)

include h hΦ hW

theorem scalar (C : Cutoff) {r a : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (ha : a = r ∨ a = -r) :
    Nonempty (Action (coeff (Φ ∘ W)) a (cost r * size K Φ W)) := by
  have hb (x : X) : |(Φ ∘ W) x| ≤ supNorm K Φ :=
    (Real.norm_eq_abs _).symm.trans_le (h.bound hΦ x)
  refine both C hr (h.composition hΦ) hb (mul_nonneg (h.derivative_nonneg hΦ)
    ENNReal.toReal_nonneg) ?_ ha
  rw [ENNReal.ofReal_mul (h.derivative_nonneg hΦ),ENNReal.ofReal_toReal hW.2.ne,
    ← eLpNorm_congr_norm_ae (f := classicalGradient (Φ ∘ W))
      (.of_forall (Initial.EntireGraph.norm_gradient _))]
  exact h.gradient_lp hΦ 2

end Range
end Curvature.Optical.Planar.Multiplier
