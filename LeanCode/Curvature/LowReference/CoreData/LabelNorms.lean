import Curvature.Aggregation.AssembledError.Covector
import Curvature.Strategy.PrefixWaves.Lengths
import Curvature.Strategy.Provisional.WaveFlux.Region
import Curvature.Strichartz.FixedFace.ClassicalPaths

/-!
# Norms on the labelled product and on the normal slab

For step 3 of `st:fd180-2:core`. The measure `dV` of the labelled product of a geometry is carried
by the inclusion in `ℝ × ℝ³` to the volume of its normal slab. For a function which is smooth up to
the caps the length of the three spatial frame derivatives is the length of the spatial
differential for `g_t`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.CapCore

open Aggregation.AssembledError (spatialLength spatialLength_frame)
open Angular (Space)
open Optical.AngularGeometry.NormalSlab (diff)
open Optical.Lapse (slab)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.PhaseSlab (lintegral_slabVolume slabVolume sliceVolume)
open Strategy.PrefixWaves (incl_slab labelled_deriv)
open Strategy.Provisional (Geometry)
open Strategy.Provisional.WaveFlux (incl_measurableEmbedding lapse_labels volume_labels)
open Strichartz (partialD partialD_parts spatialD)
open Strichartz.FixedFace (strip_parts)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S d : ℝ} (G : Geometry S d)

section Measure

/-- The measure `dV` of the labelled product is the volume of the normal slab. -/
theorem vol_labels : (G.labelled.vol G.labelled.full).map incl = slabVolume G.product := by
  let W := G.labelled.full
  have hi : Measurable (incl : W.J × Space → Event) := incl_continuous.measurable
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hi,lintegral_slabVolume G.product hf]
  refine (G.labelled.lintegral_vol W (hf.comp hi)).trans ?_
  let F (t : ℝ) : ℝ≥0∞ :=
    ∫⁻ x, ENNReal.ofReal (G.product.n (t,x)) * f (t,x) ∂sliceVolume G.product t
  have h₁ : (∫⁻ r : W.J, ∫⁻ x, (f ∘ incl) (r,x) * ENNReal.ofReal (G.labelled.n W (r,x))
      ∂G.labelled.μ (G.labelled.time W r) ∂W.dt) = ∫⁻ r : W.J, F r ∂W.dt :=
    lintegral_congr fun r => by
      rw [volume_labels]
      exact lintegral_congr fun x => by
        rw [lapse_labels,mul_comm]
        rfl
  rw [h₁,ProductSlab.Window.lintegral_dt]
  rfl

variable {F : Type*} [NormedAddCommGroup F]

/-- Norms of functions of the labels. The inclusion is a measurable embedding. -/
theorem total_labels (p : ℝ≥0∞) (Y : Event → F) :
    G.labelled.total G.labelled.full p (Y ∘ incl) = eLpNorm Y p (slabVolume G.product) := by
  rw [← vol_labels,(incl_measurableEmbedding G.labelled.full.J).eLpNorm_map_measure]
  rfl

theorem class_labels (p : ℝ≥0∞) {Y : Event → F} (h : MemLp Y p (slabVolume G.product)) :
    MemLp (Y ∘ incl) p (G.labelled.vol G.labelled.full) := by
  rw [← vol_labels] at h
  exact (incl_measurableEmbedding G.labelled.full.J).memLp_map_measure_iff.mp h

end Measure

section Length

variable {Y : Event → ℂ} (hY : ContDiffOn ℝ ∞ Y (slab S)) (q : G.labelled.full.J × Space)
include hY

/-- The spatial frame derivatives in the labels. -/
theorem partial_labels (i : Fin 3) :
    partialD (G.labelled.setting G.labelled.full) (Y ∘ incl) i.succ q =
      diff (E := Space) G.times Y (incl q) (0,G.leafFrame (incl_slab G.labelled.full q) i) := by
  have hq : incl q ∈ slab S := incl_slab G.labelled.full q
  have hd : DifferentiableWithinAt ℝ Y (slab S) (incl q) :=
    (hY _ hq).differentiableWithinAt (by simp)
  have he : G.e i.succ (incl q) = (0,G.leafFrame hq i) := by
    rw [G.leafFrame_apply]
    exact G.frame_succ hq i
  have key (L : ℂ →L[ℝ] ℝ) : Connection.D A ((G.labelled.setting G.labelled.full).e i.succ)
      (fun q => L ((Y ∘ incl) q)) q =
        L (diff (E := Space) G.times Y (incl q) (0,G.leafFrame hq i)) := by
    refine (labelled_deriv G G.labelled.full q (L.contDiff.comp_contDiffOn hY) i.succ).trans ?_
    have hf : fderivWithin ℝ (L ∘ Y) (slab S) (incl q) =
        L.comp (fderivWithin ℝ Y (slab S) (incl q)) :=
      (L.hasFDerivAt.comp_hasFDerivWithinAt _ hd.hasFDerivWithinAt).fderivWithin (G.unique _ hq)
    rw [hf,he]
    rfl
  have hm := (strip_parts (W := G.labelled.full) hY).mdifferentiable q
  have h := partialD_parts (G.labelled.setting G.labelled.full) hm i.succ
  exact Complex.ext (h.1.trans (key Complex.reCLM)) (h.2.trans (key Complex.imCLM))

/-- The length of the spatial frame derivatives is the length of the spatial differential. -/
theorem spatial_labels : ‖spatialD (G.labelled.setting G.labelled.full) (Y ∘ incl) q‖ =
    spatialLength G.product (incl q)
      ((diff (E := Space) G.times Y (incl q)).comp (.inr ℝ ℝ Space)) := by
  have hq : incl q ∈ slab S := incl_slab G.labelled.full q
  have h := spatialLength_frame (D := G.product) (p := incl q) hq.1 (G.leafFrame_ortho hq)
    ((diff (E := Space) G.times Y (incl q)).comp (.inr ℝ ℝ Space))
  refine (sq_eq_sq₀ (norm_nonneg _) (Aggregation.AssembledError.covLength_nonneg _ _ _)).mp ?_
  refine Eq.trans ?_ h.symm
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => congrArg (‖·‖ ^ 2) ?_
  exact partial_labels G hY q i

end Length

end Curvature.LowReference.CapCore
