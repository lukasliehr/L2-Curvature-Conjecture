import Curvature.Coulomb.Restart.Overlap.Crossing
import Curvature.Coulomb.Restart.Overlap.OldFrame
import Curvature.Coulomb.Data.FermiFrame

/-!
# The initial leaf of a short Fermi interval

For `st:fd198-2:short-overlap`. On a complete leaf with (S) the rotational `H¹` norm of a frame with
`‖A‖₂ + ‖dA‖₂ ≤ θ ≤ 1` is at most `J_S θ`, `J_S = 1 + C_S^{3/2}`. The numbers `C_* = 2(J_S + 1)` and
`θ = η₀(C_S,K,C_*)` give `(J_S θ + a) exp a ≤ C_* θ ≤ γ₀` if `a ≤ min(log 2, θ)`. The trace of the
second form in coordinates is its trace on the leaf.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.ShortOverlap

open Connection.Temporal (SlabFrame entriesL shape shapeTrace shape_manifold)
open Coulomb (IsSlice IsSobolev Mem cov differential length normH1 rotational size
  smooth_differential traceForm traceForm_refl windowThreshold)
open Coulomb.Overlap (crossingConstant crossingConstant_pos crossingTolerance slab_external
  tolerance_pos)
open Coulomb.Restart (intrinsic mem_of_smooth spatialArray spatialArray_smooth)
open Harmonic (X volumeMeasure)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open ProductSlab (slice_level)
open Sobolev (axis)

local notation "I" => 𝓘(ℝ, X)
local notation "A" => Optical.NormalizedPhase.Interval.model

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- The constant `C_* = 2(J_S + 1)` with `J_S = 1 + C_S^{3/2}`. -/
theorem constant_eq (C_S : ℝ) :
    crossingConstant C_S = 2 * ((1 + C_S ^ (3 / 2 : ℝ)) + 1) := by
  rw [crossingConstant]
  ring

/-- `(J_S θ + a) exp a ≤ γ₀` for `J_S = 1 + C_S^{3/2}`, `θ = η₀(C_S,K,2(J_S + 1))` and
`a ≤ min(log 2, θ)`. -/
theorem transport_bound {C_S K a : ℝ} (hC : 1 ≤ C_S)
    (ha : a ≤ min (Real.log 2) (crossingTolerance C_S K)) :
    ((1 + C_S ^ (3 / 2 : ℝ)) * crossingTolerance C_S K + a) * Real.exp a ≤
      windowThreshold C_S K := by
  have hc := crossingConstant_pos hC
  have hθ : 0 < crossingTolerance C_S K := tolerance_pos hC hc
  have hs := Real.rpow_nonneg (zero_le_one.trans hC) (3 / 2 : ℝ)
  have h₁ : Real.exp a ≤ 2 :=
    (Real.exp_le_exp.mpr (ha.trans (min_le_left _ _))).trans_eq (Real.exp_log two_pos)
  have h₂ : (1 + C_S ^ (3 / 2 : ℝ)) * crossingTolerance C_S K + a ≤
      (2 + C_S ^ (3 / 2 : ℝ)) * crossingTolerance C_S K := by
    linarith [ha.trans (min_le_right _ _)]
  have h₃ : crossingTolerance C_S K * (1 + crossingConstant C_S) ≤ windowThreshold C_S K :=
    (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  calc _ ≤ (2 + C_S ^ (3 / 2 : ℝ)) * crossingTolerance C_S K * Real.exp a :=
        mul_le_mul_of_nonneg_right h₂ (Real.exp_pos a).le
    _ ≤ (2 + C_S ^ (3 / 2 : ℝ)) * crossingTolerance C_S K * 2 :=
        mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by linarith) hθ.le)
    _ = crossingTolerance C_S K * crossingConstant C_S := by
        rw [crossingConstant]
        ring
    _ ≤ windowThreshold C_S K := by linarith

section Slab

variable {J : Time.Domain} {P : SlabMetric J} {E : Fin 3 → Event → X}

/-- The coordinate trace of the second form is its trace on the leaf. -/
theorem shape_trace (r : J) (x : X) : shapeTrace P (r.val,x) =
    traceForm (Coulomb.Leaf.riemannian P r) (Coulomb.Leaf.k P r) x := by
  rw [traceForm_refl, shapeTrace]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hd (u : X) : dι (slice r x) (mfderiv I A (slice r) x u) = ((0:ℝ),u) := slice_deriv r x u
  have h₁ : Coulomb.Leaf.second P r x (axis a) (axis b) = shape P (r.val,x) (axis a) (axis b) :=
    (shape_manifold P (slice r x) _ _).trans (congrArg₂ (fun u v : Event =>
      -P.metric (r.val,x) (P.cov P.T (r.val,x) u) v) (hd (axis a)) (hd (axis b)))
  have h₂ : CoordinateDensity.matrix (Coulomb.Leaf.metric P r) x = entriesL (P.h (r.val,x)) := by
    ext i j
    exact CoordinateDensity.matrix_apply (Coulomb.Leaf.metric P r) x i j
  have h₃ := (congrFun (congrFun (congrFun (Coulomb.Leaf.secondArray_eq P r) x) a) b).symm.trans
    ((Coulomb.Leaf.secondArray_apply P r x a b).trans h₁)
  rw [h₂, ← h₃, Coulomb.entry_refl, smul_eq_mul]
  refine congrArg (_ * ·) (congrArg (Coulomb.Leaf.k P r x) ?_)
  funext i
  fin_cases i <;> rfl

variable (h : SlabFrame P E) (hm : ∀ p ∈ P.slab, shapeTrace P p = 0) (r : J)

/-- The rotational `H¹` norm of a frame on a leaf with `‖A‖₂ + ‖dA‖₂ ≤ η ≤ 1`. -/
theorem slab_sobolev {g : BilinearField I X} (he : inducedField I A (slice r) P.field = g)
    (hg : IsRiemannian I g) {C_S η : ℝ} (hs : IsSlice hg) (hS : IsSobolev hg C_S)
    (hη : 0 ≤ η) (h₁ : η ≤ 1)
    (hb : eLpNorm (spatialArray (h.setting hm) (slice r)) 2 (volumeMeasure hg) +
      eLpNorm (length hg (differential (spatialArray (h.setting hm) (slice r)))) 2
        (volumeMeasure hg) ≤ ENNReal.ofReal η) :
    let Γ := rotational hg.toSmoothMetric fun i x => E i (r.val,x)
    normH1 hg Γ (cov hg.toSmoothMetric Γ) ≤ (1 + C_S ^ (3 / 2 : ℝ)) * η := by
  intro Γ
  have hΓ : Coulomb.Restart.external (h.setting hm) (slice r) = Γ := slab_external h hm r he hg
  have ht := hb.trans_lt ENNReal.ofReal_lt_top
  have hf₁ := (le_add_right le_rfl).trans_lt ht
  have hf₂ := (le_add_left le_rfl).trans_lt ht
  rw [← hΓ]
  subst he
  have L := slice_level (J := J) r
  have hA := spatialArray_smooth (h.setting hm) L
  have hd : Mem hg 2 (differential (spatialArray (h.setting hm) (slice r))) :=
    mem_of_smooth (smooth_differential hg.toSmoothMetric hA) hf₂
  have h₂ : MemLp (spatialArray (h.setting hm) (slice r)) 2 (volumeMeasure hg) :=
    ⟨hA.continuous.aestronglyMeasurable, hf₁⟩
  have hb' : lpNorm (spatialArray (h.setting hm) (slice r)) 2 (volumeMeasure hg) +
      size hg 2 (differential (spatialArray (h.setting hm) (slice r))) ≤ η := by
    rw [← toReal_eLpNorm h₂.aestronglyMeasurable, size, ← ENNReal.toReal_add hf₁.ne hf₂.ne]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hη)
  obtain ⟨-, -, h₃, h₄, -⟩ := intrinsic (h.setting hm) L hs hS h₂ hd hb' h₁
  exact h₃.trans h₄

end Slab

end Curvature.Terminal.ShortOverlap
