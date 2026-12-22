import Curvature.Optical.Bootstrap.Joint.Path.Rays

/-!
# Joint measurability from the actual ray representatives

For `st:fd112-2:mass`, the primitive has continuous time dependence
on almost every ray. Approximate the time parameter by simple functions.
Only countably many spatial representatives occur in the approximants,
so their exceptional sets can be removed simultaneously.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint

open Sharp (X slab time primitive)
open Heat.Parameter (Time)
open Planar.Euclidean (Output)
open Hodge (intervalMeasure)
open Massive.EnergyProduct (restrict)

variable {s : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {u : PlaneEvent → E}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

theorem path_of_rays (hc : ClassicalPath (s := s) u)
    (hr : ∀ᵐ x ∂volume, ContinuousOn (fun t => u (t,x)) (Icc 0 s)) : Path s u := by
  borelize E
  obtain ⟨v,hv,he⟩ := hc
  refine path_of_classical ?_ ⟨v,hv,he⟩
  have hm : MeasurableEmbedding (fun z : Time s × X => (z.1.val,z.2)) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap MeasurableEmbedding.id
  rw [← (Planar.Bands.restrict_measure s).map_eq,hm.aestronglyMeasurable_map_iff]
  change AEStronglyMeasurable (restrict s u) ((intervalMeasure s).prod volume)
  have hid : StronglyMeasurable (id : Time s → Time s) := stronglyMeasurable_id
  let a := hid.approx
  let U (n : ℕ) (z : Time s × X) := v (a n z.1) z.2
  have hu (n : ℕ) : Measurable (U n) := by
    have hh : Measurable fun z : (a n).range × X => v z.1 z.2 :=
      measurable_from_prod_countable_right fun t => (Lp.stronglyMeasurable (v t)).measurable
    let T (t : Time s) : (a n).range := ⟨a n t,SimpleFunc.mem_range_self _ _⟩
    have ht : Measurable T := (a n).measurable.subtype_mk
    exact hh.comp ((ht.comp measurable_fst).prodMk measurable_snd)
  have hall : ∀ᵐ x ∂volume, ∀ n : ℕ, ∀ t : (a n).range, v t x = u (t.val,x) :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun t => he t
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := U)
    (fun n => (hu n).aestronglyMeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hr.and hall)] with z hz
  have ht := ((continuousOn_iff_continuous_restrict.mp hz.1).tendsto z.1).comp
    (hid.tendsto_approx z.1)
  exact ht.congr (fun n => (hz.2 n ⟨a n z.1,SimpleFunc.mem_range_self _ _⟩).symm)

theorem output_path' (hu : Output s u) : Path s (primitive s u) := by
  refine path_of_rays (output_classical hu) ?_
  filter_upwards [hu.rays] with x hx
  exact (intervalIntegral.continuousOn_primitive_Icc
    (show IntegrableOn (fun t => u (t,x)) (Icc 0 s) volume from hx)).congr
      (fun _ ht => Sharp.primitive_eq_volume ht (hasFiniteIntegral_iff_enorm.mp hx.2))

theorem output_path (_hs : 0 < s) (hu : Output s u) : Path s (primitive s u) :=
  output_path' hu

end Curvature.Optical.Bootstrap.Joint
