import Curvature.Connection.Temporal.SlabFrame
import Curvature.Coulomb.Restart.Intrinsic.Norms
import Curvature.Coulomb.Restart.LeafLogarithm
import Curvature.Coulomb.Restart.RotatedFrame
import Curvature.ProductSlab.SliceHessian

/-!
# The external connection of a Coulomb frame on a leaf

For Corollary `st:coulomb-restart:smooth-family:overlap`. On a leaf the trace of the covariant
derivative of the external one-form `Γ(X) = (A_X)_rot` is the rotational part of the spatial
divergence `S`. Hence `div_g Γ = 0` weakly for a frame with the rotational Coulomb condition of
Definition `st:connection:connection` (5). For a smooth frame of a normal product `Γ` is the
rotational connection of the frame for the slice metric, and `‖Γ‖₃ ≤ C_S^{1/2} η` if
`‖A‖₂ + ‖dA‖₂ ≤ η ≤ 1`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Overlap

open Connection (D Level Setting)
open Connection.Temporal (SlabFrame shapeTrace)
open Harmonic (X volumeMeasure)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open ProductSlab (slice_injective slice_level)
open Restart

section Leaf

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- The trace of `∇Γ` is the rotational part of the spatial divergence. -/
theorem external_trace {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    [IsManifold 𝓘(ℝ, X) ∞ N] {s : ℝ} {j : N → M} (L : Level I 𝓘(ℝ, X) t s j) (p : N)
    (α β : Fin 3) :
    traceForm (C.spatial L) (cov (C.spatial L).toSmoothMetric (external C j)) p α β =
      C.S (j p) α.succ β.succ := by
  have hF := leaf_frame C L
  have hS : C.S (j p) α.succ β.succ = ∑ i : Fin 3,
      (D I (C.e i.succ) (fun q => C.A i.succ q α.succ β.succ) (j p) -
        ∑ l, C.r i (j p) l i * C.A l.succ (j p) α.succ β.succ) := by
    simp only [Setting.S, Matrix.sum_apply, Matrix.sub_apply, Connection.matrix, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul]
  rw [hS, traceForm, Sequence.Bundle.trace_apply (C.spatial L) (hF.ortho p), Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hF.basis_apply]
  refine (external_derivative C L p i i α β).trans ?_
  rw [← derivative_entry C L]
  refine congrArg (· - ∑ l, C.r i (j p) l i * C.r l (j p) α β) ?_
  have h := mfderiv_comp_apply p ((C.smooth_A i.succ α.succ β.succ).mdifferentiable (j p))
    (L.smooth.mdifferentiable (by simp) p) (C.leafE 𝓘(ℝ, X) j i p)
  rw [C.push_leafE L] at h
  exact h

/-- The external one-form of a Coulomb frame is weakly divergence-free on every leaf. -/
theorem coulomb_divergence {s : ℝ} {j : X → M} (L : Level I 𝓘(ℝ, X) t s j) (h : C.Coulomb)
    (w : Tests X Mat₃) : divergence (C.spatial L) (external C j) w = 0 := by
  refine (divergence_trace_iff (C.spatial L) (external_smooth C L)).mpr (fun x => ?_) w
  ext α β
  rw [external_trace C L]
  exact congrFun (congrFun (h (j x)) α) β

end Leaf

section Slab

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "I" => 𝓘(ℝ, X)
local notation "A" => Optical.NormalizedPhase.Interval.model

variable {J : Time.Domain} {P : SlabMetric J} {E : Fin 3 → Event → X} (h : SlabFrame P E)
    (hm : ∀ p ∈ P.slab, shapeTrace P p = 0) (r : J)

/-- The leaf frame of the setting is the given frame. -/
theorem slab_leafE (i : Fin 3) (x : X) :
    (h.setting hm).leafE I (slice r) i x = E i (r.val,x) :=
  slice_injective r x (((h.setting hm).push_leafE (slice_level r) i x).trans
    ((h.basis_succ (slice r x) i).trans (Leaf.lift_slice (E i) r x)))

/-- The external one-form of the setting is the rotational connection for the slice metric. -/
theorem slab_external {g : BilinearField I X} (he : inducedField I A (slice r) P.field = g)
    (hg : IsRiemannian I g) : external (h.setting hm) (slice r) =
      rotational hg.toSmoothMetric fun i x => E i (r.val,x) := by
  subst he
  rw [external_eq (h.setting hm) (slice_level r)]
  exact congrArg (rotational _) (funext₂ (slab_leafE h hm r))

/-- The external connection of a Coulomb frame on a leaf where `‖A‖₂ + ‖dA‖₂ ≤ η ≤ 1`. -/
theorem slab_bounds {g : BilinearField I X} (he : inducedField I A (slice r) P.field = g)
    (hg : IsRiemannian I g) {C_S η : ℝ} (hs : IsSlice hg) (hS : IsSobolev hg C_S)
    (hC : (h.setting hm).Coulomb) (hη : 0 ≤ η) (h₁ : η ≤ 1)
    (hb : eLpNorm (spatialArray (h.setting hm) (slice r)) 2 (volumeMeasure hg) +
      eLpNorm (length hg (differential (spatialArray (h.setting hm) (slice r)))) 2
        (volumeMeasure hg) ≤ ENNReal.ofReal η) :
    let Γ := rotational hg.toSmoothMetric fun i x => E i (r.val,x)
    Mem hg 2 Γ ∧ Mem hg 3 Γ ∧ size hg 3 Γ ≤ C_S ^ (1 / 2 : ℝ) * η ∧
      ∀ w : Tests X Mat₃, divergence hg Γ w = 0 := by
  intro Γ
  have hΓ : external (h.setting hm) (slice r) = Γ := slab_external h hm r he hg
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
  obtain ⟨-, hi, -, -, h₃, h₄⟩ := intrinsic (h.setting hm) L hs hS h₂ hd hb' h₁
  exact ⟨hi.value, h₃, h₄, coulomb_divergence (h.setting hm) L hC⟩

end Slab

end Curvature.Coulomb.Overlap
