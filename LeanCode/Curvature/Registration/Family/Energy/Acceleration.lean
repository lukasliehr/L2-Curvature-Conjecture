import Curvature.Registration.Family.Energy.Pullback
import Curvature.Registration.Family.Fields
import Curvature.ScalarRegion.Energy

/-!
# The lapse gradient in the pulled-back frame

For `st:fm195-2:strip-energy`, use the supplied essential supremum on
the actual reference measure. The comparison constant here can differ
from the constant in the signed potential bounds.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Family.Energy
open Temporal (Model)
open ScalarRegion (CutData Frame)

variable (R : UnitSlab true) {S : CutData} (F : Frame S) {p : Model}

theorem log_length (q : R.M) :
    R.logLength q = √(∑ i, R.C.a i q ^ 2) := by
  rw [R.logLength_acceleration]
  congr 1
  conv_lhs =>
    arg 1
    rw [R.C.acceleration_expansion]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [R.C.metric.symm q,sq]
    rfl

theorem continuous_log_length : Continuous R.logLength := by
  have he : R.logLength = fun p => √(R.C.normSqA p) := funext (log_length R)
  rw [he]
  exact R.C.smooth_normSqA.mdifferentiable.continuous.sqrt

theorem acc_sq (hs : S.O ⊆ SpatialCap.slab) (hp : p ∈ S.O) (hn : S.n = R.n ∘ R.Y)
    (he : ∀ i, R.frame p.1 p.2 (F.e p i) = R.C.e i (R.Y p)) :
    √(F.accSq p) = R.logLength (R.Y p) := by
  have hL : SmoothScalar (𝓡∂ 4) (Real.log ∘ R.n) :=
    R.C.lapse_smooth.log fun q => lapse_pos (R.C.timelike q)
  rw [log_length,Frame.accSq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Frame.a,hn,← Function.comp_assoc,derivative_pullback R hs hp (hL.mdifferentiable _),
    he,R.C.acceleration_log]
  rfl

theorem acceleration (hs : S.O ⊆ SpatialCap.slab) (hn : S.n = R.n ∘ R.Y)
    (he : ∀ q ∈ S.O, ∀ i, R.frame q.1 q.2 (F.e q i) = R.C.e i (R.Y q))
    {D : Set R.M} (hm : S.bulkMeasure.map R.Y = R.dV.restrict D) :
    F.Aacc ≤ eLpNorm R.logLength ⊤ R.dV := by
  have hy : AEMeasurable R.Y S.bulkMeasure :=
    (R.Y_smooth.continuousOn.mono
      (show S.Ω ⊆ SpatialCap.slab from fun _ hp => hs hp.1)).aemeasurable S.compact.measurableSet
  have hu : AEStronglyMeasurable R.logLength (S.bulkMeasure.map R.Y) :=
    (continuous_log_length R).aestronglyMeasurable
  have ha : F.Aacc = eLpNorm (R.logLength ∘ R.Y) ⊤ S.bulkMeasure :=
    eLpNorm_congr_ae (S.ae_bulk.mono fun _ hp => acc_sq R F hs hp.1 hn (he _ hp.1))
  rw [ha,← eLpNorm_map_measure hu hy,hm]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

end Curvature.Registration.Family.Energy
