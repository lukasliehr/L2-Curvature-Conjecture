import Curvature.Optical.Massive.EnergySpace.Face.Cap
import Curvature.Optical.Massive.FaceTraces.Inputs.Smooth
import Curvature.Optical.Bootstrap.Energy.Weak
import Curvature.Optical.ParallelFrame.RaySup.Basic

/-!
# Smooth weak gradients with only slice bounds

Use the Cartesian component rule to identify all smooth
derivatives before assuming any global square integrability.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace.Face

open Sharp (X time slab openSlab)
open Sharp.Frame (Leaf ListSpace Slab)
open Sobolev (L2Class axis Gradient)
open Heat.Parameter (Time)
open FaceTraces.Inputs (grad grad_eq grad_smooth weak_space)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s C₀ h η : ℝ} (D : Massive.Face C₀ h η s E M) (hc : h+η ≤ (2*C₀)⁻¹)
    {r : ℕ} {u : Base → ListSpace r} (hu : ContDiffOn ℝ ∞ u (Strip s))

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def rows (u : Base → ListSpace r) (z : Base) :=
  (L D hc (clock (D.family hc) z.1)).rows (fun x => u (z.1,x)) z.2

include hc hu

theorem weak : (shift (D.family hc) r).Weak u (rows D hc u) := by
  intro i
  letI : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  refine (Sobolev.hasWeakDeriv_of_contDiffOn ((hu.mono Planar.open_subset).of_le (by simp))
    ((0,axis i) : Base)).congr EventuallyEq.rfl ?_
  filter_upwards [ae_restrict_mem (openSlab s).isOpen.measurableSet] with z hz
  have hd := ClosedData.slice_fderiv (Planar.open_subset hz).1
    (hu.differentiableOn (by simp) _ (Planar.open_subset hz))
  rw [fderivWithin_of_mem_nhds (show ClosedData.cylinder 0 s X ∈ 𝓝 z from
    mem_of_superset ((openSlab s).isOpen.mem_nhds hz) Planar.open_subset)] at hd
  let B := L D hc (clock (D.family hc) z.1)
  change _ = B.derivative (fun y => u (z.1,y)) z.2 (axis i) + B.correction z.2 (axis i) (u z)
  rw [Leaf.derivative_apply,hd.fderiv,sub_add_cancel]
  rfl

theorem measurable : AEStronglyMeasurable (rows D hc u) (slab s) := by
  have hd := Slab.spatial (f := fun t x => u (t,x)) D.time.1 hu
  have hg : AEStronglyMeasurable (fun z : Base =>
      Sobolev.classicalGradient (fun x => u (z.1,x)) z.2) (slab s) := by
    rw [Sharp.slab_closed]
    exact ((contDiffOn_piLp 2).mpr fun i => hd.clm_apply
      (contDiffOn_const (c := axis i))).continuousOn.aestronglyMeasurable
        (measurableSet_Icc.prod MeasurableSet.univ)
  have hm : AEStronglyMeasurable u (slab s) := by
    rw [Sharp.slab_closed]
    exact hu.continuousOn.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  exact hg.sub ((shift (D.family hc) r).measurable hm)

omit hc in
theorem space_unique (v : D.EnergyData u) : v.dx =ᵐ[slab s] grad D.toSetting u := by
  refine v.space_weak.unique_local (weak_space D.toSetting hu) ?_ ?_
  · have hm := v.space_mem
    rw [Sharp.slab_open] at hm
    exact locallyIntegrableOn_of_locallyIntegrable_restrict (hm.locallyIntegrable (by norm_num))
  exact ((grad_smooth D.toSetting hu).continuousOn.mono
    Planar.open_subset).locallyIntegrableOn (openSlab s).isOpen.measurableSet

omit hu in
theorem row_size (u : Base → ListSpace r) :
    eLpNorm (rows D hc u) 2 (slab s) ≤ ENNReal.ofReal (√(4*C₀)) * eLpNorm (grad D.toSetting u) 2 (slab s) ∧
    eLpNorm (grad D.toSetting u) 2 (slab s) ≤ ENNReal.ofReal (√(4*C₀)) * eLpNorm (rows D hc u) 2 (slab s) := by
  have hh (z : Base) (hz : z ∈ Strip s) :
      ‖rows D hc u z‖ ≤ √(4*C₀) * ‖grad D.toSetting u z‖ ∧
      ‖grad D.toSetting u z‖ ≤ √(4*C₀) * ‖rows D hc u z‖ := by
    rcases z with ⟨t,x⟩
    have e : clock (D.family hc) t = ⟨t,hz.1⟩ := clock_eq (D.family hc) ⟨t,hz.1⟩
    change ‖(L D hc (clock (D.family hc) t)).rows (fun y => u (t,y)) x‖ ≤
      √(4*C₀) * ‖grad D.toSetting u (t,x)‖ ∧ _
    have hl := length D hc ⟨t,hz.1⟩ (fun y => u (t,y)) x
    have ha := (L D hc ⟨t,hz.1⟩).gradLength_bounds (fun y => u (t,y)) x
    rw [hl] at ha
    simp only [rows,e,grad_eq D.toSetting u hz.1]
    exact ha
  exact ⟨eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((RaySup.mem_strip s).mono fun z hz => (hh z hz).1) _,
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((RaySup.mem_strip s).mono fun z hz => (hh z hz).2) _⟩

end Curvature.Optical.Massive.EnergySpace.Face
