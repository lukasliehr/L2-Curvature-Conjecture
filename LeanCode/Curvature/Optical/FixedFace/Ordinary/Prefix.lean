import Curvature.Optical.PlaneEnergy.Face
import Curvature.Optical.PlaneEnergy.Hodge.Slab

/-!
# Restriction of the plane energy to a shorter time interval

For the prefixes in `st:fd109-2:ordinary-data` and `st:first-optical:fixed-ordinary:energy`.
Lengths and first derivatives at a point do not see the right endpoint. The measures restrict, so
bulk norms and time suprema decrease and the norms at the initial cap are the same.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.PlaneEnergy

open Sharp (X slab)
open Sharp.Frame (basis SlabField Smooth slabMeasure densityMeasure)
open Planar (Base strip)
open Heat.Plane (Comparable)

variable {K s s' : ℝ}

/-- The plane energy `G` is the restriction of `H` to `[0,s']`. -/
structure Prefix (G : PlaneEnergy K s') (H : PlaneEnergy K s) : Prop where
  le : s' ≤ s
  sections : ∀ t ∈ Icc 0 s', G.P t = H.P t
  lapse : ∀ z ∈ strip s', G.n z = H.n z
  connection : ∀ z ∈ strip s', G.A z = H.A z

namespace Prefix

variable {G : PlaneEnergy K s'} {H : PlaneEnergy K s} (R : G.Prefix H) {r : ℕ}
  {F : SlabField 0 r} {z : Base}

include R

theorem strip_subset : strip s' ⊆ strip s :=
  prod_mono (Icc_subset_Icc_right R.le) subset_rfl

theorem length (F : SlabField 0 r) (hz : z ∈ strip s') : G.length F z = H.length F z := by
  simp only [PlaneEnergy.length,flat,R.sections z.1 hz.1]

theorem gradient (F : SlabField 0 r) (hz : z ∈ strip s') : G.gradient F z = H.gradient F z := by
  simp only [PlaneEnergy.gradient,R.sections z.1 hz.1]

theorem DL (hF : Smooth s F) (hz : z ∈ strip s') : G.DL F z = H.DL F z := by
  have h (I : Fin 0 → Fin 2) (J : Fin r → Fin 2) :
      derivWithin (fun t => Tensor.components basis 0 r (F (t,z.2)) (I,J)) (Icc 0 s') z.1 =
        derivWithin (fun t => Tensor.components basis 0 r (F (t,z.2)) (I,J)) (Icc 0 s) z.1 := by
    refine derivWithin_subset (Icc_subset_Icc_right R.le)
      (uniqueDiffOn_Icc G.time.1 _ hz.1) ?_
    exact (ClosedData.time_derivative
      (((hF I J).differentiableOn (by simp)) z (R.strip_subset hz))).differentiableWithinAt
  simp only [PlaneEnergy.DL,Dt,SectionCurl.Dt,R.lapse z hz,R.connection z hz,h]

theorem measure (f : Base → ℝ) (g : Base → ℝ) (h : ∀ z ∈ strip s', f z = g z) :
    densityMeasure (slab s') f = (densityMeasure (slab s) g).restrict (strip s') := by
  have hm : MeasurableSet (strip s') := measurableSet_Icc.prod MeasurableSet.univ
  have hs : slab s' = (slab s).restrict (strip s') := by
    rw [slab_restrict,slab_restrict,Measure.restrict_restrict hm,
      inter_eq_left.mpr R.strip_subset]
  rw [densityMeasure,densityMeasure,restrict_withDensity hm,← hs,slab_restrict]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem hm] with z hz
  rw [h z hz]

theorem μ_eq : G.μ = H.μ.restrict (strip s') :=
  R.measure _ _ fun z hz => by rw [R.sections z.1 hz.1]

theorem ν_eq : G.ν = H.ν.restrict (strip s') := by
  have hm : MeasurableSet (strip s') := measurableSet_Icc.prod MeasurableSet.univ
  rw [ν,ν,R.μ_eq,densityMeasure,densityMeasure,restrict_withDensity hm]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem hm] with z hz
  rw [R.lapse z hz]

/-- Bulk norms decrease, for both bulk measures. -/
theorem norm_le {f g : Base → ℝ} (h : ∀ z ∈ strip s', f z = g z) (p : ℝ≥0∞) :
    eLpNorm f p G.ν ≤ eLpNorm g p H.ν ∧ eLpNorm f p G.μ ≤ eLpNorm g p H.μ := by
  have hm : MeasurableSet (strip s') := measurableSet_Icc.prod MeasurableSet.univ
  have hc (m : Measure Base) : eLpNorm f p (m.restrict (strip s')) ≤ eLpNorm g p m := by
    refine le_of_eq_of_le (eLpNorm_congr_ae ?_) (eLpNorm_restrict_le g p m (strip s'))
    filter_upwards [ae_restrict_mem hm] with z hz using h z hz
  exact ⟨by rw [R.ν_eq]; exact hc _,by rw [R.μ_eq]; exact hc _⟩

theorem bulk (F : SlabField 0 r) (p : ℝ≥0∞) : G.bulk F p ≤ H.bulk F p :=
  (R.norm_le (fun _ hz => R.length F hz) p).1

theorem bulk_gradient (F : SlabField 0 r) (p : ℝ≥0∞) :
    G.bulk (G.gradient F) p ≤ H.bulk (H.gradient F) p :=
  (R.norm_le (fun z hz => (R.length _ hz).trans
    (congrArg (Tensor.metricNorm (H.flat z)) (R.gradient F hz))) p).1

theorem bulk_DL (hF : Smooth s F) (p : ℝ≥0∞) : G.bulk (G.DL F) p ≤ H.bulk (H.DL F) p :=
  (R.norm_le (fun z hz => (R.length _ hz).trans
    (congrArg (Tensor.metricNorm (H.flat z)) (R.DL hF hz))) p).1

theorem cap (F : SlabField 0 r) (p : ℝ≥0∞) : G.cap F p = H.cap F p := by
  have h : (0:ℝ) ∈ Icc 0 s' := left_mem_Icc.mpr G.time.1.le
  rw [PlaneEnergy.cap,PlaneEnergy.cap,area,area,R.sections 0 h]
  exact congrArg (fun f => eLpNorm f p (H.P 0).μ) (funext fun x => R.length F ⟨h,mem_univ x⟩)

theorem E (hF : Smooth s F) : G.E F ≤ H.E F := by
  rw [E_eq,E_eq,R.cap,R.cap]
  gcongr
  · exact R.bulk F 2
  · exact R.bulk_gradient F 2
  · exact R.bulk_DL hF 2

theorem Q (F : SlabField 0 r) : G.Q F ≤ H.Q F := by
  refine iSup_mono fun x => ?_
  have hs : Sharp.time s' = (Sharp.time s).restrict (Icc 0 s') := by
    rw [Sharp.time,Sharp.time,Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc_right R.le)]
  rw [hs]
  refine le_of_eq_of_le (eLpNorm_congr_ae ?_) (eLpNorm_restrict_le _ 2 _ (Icc 0 s'))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact R.length F ⟨ht,mem_univ x⟩

theorem S (F : SlabField 0 r) : G.S F ≤ H.S F := by
  refine eLpNorm_mono_enorm fun x => ?_
  simp only [enorm_eq_self]
  refine iSup₂_le fun t ht => ?_
  rw [R.length F ⟨ht,mem_univ x⟩]
  exact le_iSup₂ (f := fun t (_ : t ∈ Icc 0 s) => ENNReal.ofReal (H.length F (t,x))) t
    ⟨ht.1,ht.2.trans R.le⟩

end Prefix
end Curvature.Optical.PlaneEnergy
