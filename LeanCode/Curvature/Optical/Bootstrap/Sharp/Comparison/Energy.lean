import Curvature.Optical.Bootstrap.Sharp.Comparison.Spatial

/-!
# Exact planar energy of an arbitrary finite-energy list

In step 3 of `st:a16-sharp:main`, keep the specified Hodge derivatives
when constructing the planar bulk data. Their lists agree on the
whole strip. Uniqueness of the continuous time representative then
identifies the cap before comparing the two interpolation norms.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.SharpEstimate

open Sharp (X Cutoff slab)
open Sharp.Frame (components ListSpace)
open Heat (Profiles)
open Sobolev (Gradient)
open Resolvent (gradientWords)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {q r : ℕ} {u : PlaneEvent → ListSpace (0+q)}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem words_mem {g : PlaneEvent → Gradient 2 (ListSpace r)} (hg : MemLp g 2 (slab s)) :
    MemLp (gradientWords r ∘ g) 2 (slab s) :=
  hg.continuousLinearMap_comp (gradientWords r).toContinuousLinearEquiv.toContinuousLinearMap

variable (v : A.setting.EnergyData u)

def planarData : A.planar.Bulk (decode A u) where
  dt := decode A v.dt
  dx := decode A (gradientWords (0+q) ∘ v.dx)
  time_weak := weak_time A v.time_weak
  space_weak := weak_space A v
  value_mem := decode_mem A v.mem
  time_mem := decode_mem A v.time_mem
  space_mem := decode_mem A (words_mem v.space_mem)

theorem planar_derivatives {z : PlaneEvent} (hz : z ∈ Planar.strip s) :
    A.planar.entries (planarData A v).dt z = v.dt z ∧
      A.planar.entries (planarData A v).dx z = (gradientWords (0+q) ∘ v.dx) z := by
  constructor
  · exact decode_entries A v.dt hz
  · exact decode_entries A (q := q+1) (gradientWords (0+q) ∘ v.dx) hz

theorem planar_value : EqOn (planarData A v).value v.value (Icc 0 s) :=
  ((planarData A v).timeValue.congr (decode_ae A u)).unique v.timeValue A.duration

theorem planar_initial (x : X) :
    (planarData A v).initial x = (components (A.setting.e 0 x) 0 q).symm (v.value 0 x) := by
  rw [Planar.Geometry.Bulk.initial,planar_value A v A.setting.initial]
  rfl

theorem planar_cap : (planarData A v).traceSize = A.setting.capSize (v.value 0) := by
  rw [Planar.Geometry.Bulk.traceSize,Planar.Geometry.Bulk.trace,planar_value A v A.setting.initial]
  exact (Energy.cap A.setting A.planar A.metric (fun _ _ => rfl) _).symm

theorem planar_size : (planarData A v).size = v.size := by
  have ht : A.planar.two (planarData A v).dt = eLpNorm v.dt 2 (slab s) := by
    rw [A.planar.two_eq]
    exact eLpNorm_congr_ae (decode_ae A v.dt)
  have hx : A.planar.two (planarData A v).dx = eLpNorm v.dx 2 (slab s) := by
    rw [A.planar.two_eq]
    refine eLpNorm_congr_norm_ae ?_
    filter_upwards [RaySup.mem_strip s] with z hz
    rw [(planar_derivatives A v hz).2]
    exact (gradientWords (0+q)).norm_map (v.dx z)
  rw [Planar.Geometry.Bulk.size,ht,hx,planar_cap,A.planar.two_eq,
    eLpNorm_congr_ae (decode_ae A u),Hodge.Setting.EnergyData.size,Hodge.Setting.EnergyData.bulk]
  ac_rfl

theorem energy_eq (hu : A.setting.energy u < ⊤) :
    A.planar.energy (decode A u) = A.setting.energy u := by
  obtain ⟨d,_⟩ := A.setting.energy_finite.mp hu
  rw [A.planar.energy_of_bulk (planarData A d),planar_size,(A.setting.sizes d).2]

end Curvature.Optical.Bootstrap.SharpEstimate
