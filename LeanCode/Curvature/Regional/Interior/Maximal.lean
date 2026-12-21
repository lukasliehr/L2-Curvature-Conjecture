import Curvature.Registration.Family.Cylinder.Connection
import Curvature.Geometry.Current.OneForm

/-!
# Maximality in a relative normal chart

For `st:fd188-2:interior`, transport the connection on the original
side and compare the two spatial traces using the common observer.
Subtracting the shared time slot leaves precisely the spatial trace.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.UnitSlab

open Temporal (Model)
local notation "A" => 𝓡∂ 4

variable (R : UnitSlab true) {O : Set Model} {z : Model}

theorem coord_maximal (ho : O ⊆ SpatialCap.slab) (hu : UniqueDiffOn ℝ O) (hz : z ∈ O)
    (b : Basis Slot ℝ Model) (hb : Observer.LorentzFrame (R.coordMetric z).toBilinForm b 0)
    (ht : b 0 = R.coordT z) :
    ∑ i : Spatial, Bel.Region.second O R.coordMetric R.coordT z (b i.succ) (b i.succ) = 0 := by
  let L := R.frame z.1 z.2
  let k := -(((R.g (R.Y z)).toBilinForm.comp
    (R.C.metric.vectorDerivative R.T (R.Y z)).toLinearMap LinearMap.id).comp
      L.toLinearMap L.toLinearMap)
  have he (v w : Model) : k v w = R.C.second (R.Y z) (L v) (L w) := rfl
  have hc : Bel.ChartSmooth O R.coordT := fun q hq => by
    obtain ⟨f,U,hU,hm,hf,h⟩ := R.coordT_smooth q (ho hq)
    exact ⟨f,U,hU,hm,hf,h.mono (inter_subset_inter_left _ ho)⟩
  have hd (v w : Model) : Bel.Region.second O R.coordMetric R.coordT z v w = k v w := by
    rw [Bel.Region.second,R.coordMetric_apply,Bel.Region.D,
      R.derivative_pull ho hu hz hc (R.C.metric.smooth_normal R.slab.clock R.slab.timelike)
        (fun _ hw => R.coordT_push (ho hw))]
    rfl
  have hb' := hb.ortho
  have hf := (R.coordFrame_ortho (ho hz)).ortho
  rw [R.coordFrame_zero (ho hz)] at hf
  rw [ht] at hb'
  have ht' := Current.sum_diagonal hb' hf k
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (f := fun i => k (R.coordFrame z i) (R.coordFrame z i)),
    ht,R.coordFrame_zero (ho hz)] at ht'
  simp_rw [hd]
  refine (add_left_cancel ht').trans ?_
  refine Eq.trans ?_ (R.C.trace_zero (R.Y z))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he,show L = R.frame z.1 z.2 from rfl,R.coordFrame_push (ho hz)]
  rfl

end Curvature.Registration.UnitSlab
