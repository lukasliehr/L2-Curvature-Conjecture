import Curvature.Optical.Massive.EnergySpace.Bridge
import Curvature.Optical.Massive.EnergySpace.Bridge.Frame

/-!
# Unweighted component spaces for the weighted weak equations

For `st:fm110-2:energy-space`, no smoothness of the input and
no derivative estimates are assumed. The common initial trace
is supplied by the weak time derivative on the open slab.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab openSlab RealEnergy)
open Sharp.Euclidean (InEnergy energy)
open Sharp.Frame (Leaf ListSpace Slab)
open Sobolev (L2Class Hs axis Gradient)
open Heat.Parameter (Time)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s C₀ h η : ℝ} (D : Leaves C₀ h η s E M) (hc : h+η ≤ (2*C₀)⁻¹)
    {r : ℕ} {u : Base → ListSpace r}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

namespace Weak
include hc

theorem standard {w : Base → Gradient 2 (ListSpace r)}
    (hu : MemLp u 2 (slab s)) (hw : MemLp w 2 (slab s)) (h : D.WeakGradient u w) :
    (shift (D.family hc) r).Weak u (unframe (D.family hc) w) :=
  (weighted_iff D hc hu (unframe_mem _ hw)).mp
    (h.congr EventuallyEq.rfl (frame_unframe_ae _ w).symm)

theorem spatial_iff (hu : MemLp u 2 (slab s)) :
    (∃ w, MemLp w 2 (slab s) ∧ D.WeakGradient u w) ↔
      ∃ U : ℝ → Hs.realSpace 1 2 (ListSpace r), Spatial s u U := by
  rw [← (shift (D.family hc) r).iff_spatial hu]
  constructor
  · rintro ⟨w,hw,h⟩
    exact ⟨_,unframe_mem _ hw,standard D hc hu hw h⟩
  rintro ⟨w,hw,h⟩
  exact ⟨_,frame_mem _ hw,(weighted_iff D hc hu hw).mpr h⟩

theorem to_flat (v : D.EnergyData u) : InEnergy s u := by
  have hg := (shift (D.family hc) r).recover v.mem (unframe_mem _ v.space_mem)
    (standard D hc v.mem v.space_mem v.space_weak)
  exact (Sharp.Euclidean.inEnergy_iff D.time.1).mpr
    ⟨v.mem,_,_,v.time_mem,hg.mem,v.time_weak,(slice_iff v.mem hg.mem).mp hg⟩

theorem from_flat {d : RealEnergy s (ListSpace r)} (he : d.v =ᵐ[slab s] u) :
    Nonempty (D.EnergyData u) := by
  have hv := d.v_mem.ae_eq he
  have hg := d.sliceGradient.congr he EventuallyEq.rfl
  obtain ⟨hm,hw,_⟩ := (shift (D.family hc) r).forward hv hg
  exact ⟨⟨d.dt,_,hv,d.dt_mem,frame_mem _ hm,
    d.time_weak.congr (by rw [← Sharp.slab_open]; exact he) EventuallyEq.rfl,
    (weighted_iff D hc hv hm).mpr hw⟩⟩

theorem domain : Nonempty (D.EnergyData u) ↔ InEnergy s u := by
  constructor
  · rintro ⟨v⟩
    exact to_flat D hc v
  rintro ⟨d,hd⟩
  exact from_flat D hc hd.symm

theorem sizes (v : D.EnergyData u) {d : RealEnergy s (ListSpace r)} (he : d.v =ᵐ[slab s] u) :
    d.size ≤ ENNReal.ofReal (smoothCost (4*C₀) r) * v.size ∧
    v.size ≤ ENNReal.ofReal (smoothCost (4*C₀) r) * d.size := by
  have ht : d.dt =ᵐ[slab s] v.dt := by
    rw [Sharp.slab_open] at he ⊢
    exact d.time_weak.eq_of_source v.time_weak he
  have hv := ((timeValue d).congr he).unique v.timeValue D.time.1 D.initial
  obtain ⟨h₁,h₂⟩ := bulk_transfer (shift (D.family hc) r) (unframe_mem _ v.space_mem)
    (standard D hc v.mem v.space_mem v.space_weak) he
  have ha := frame_size (D.family hc) (unframe (D.family hc) v.dx)
  rw [eLpNorm_congr_ae (frame_unframe_ae _ _)] at ha
  have hn : (2:ℝ≥0∞) ≤ ENNReal.ofReal (√(4*C₀)) := by
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal ((Real.le_sqrt (by norm_num)
      (by have := D.one; positivity)).mpr (by linarith only [D.one]))
  have hb : v.bulk = eLpNorm v.dt 2 (slab s) +
      eLpNorm v.dx 2 (slab s) + eLpNorm u 2 (slab s) := by
    rw [Hodge.Setting.EnergyData.bulk]
    exact (show ∀ a b c : ℝ≥0∞, a+b+c = c+b+a by intros; ac_rfl) _ _ _
  rw [Sharp.RealEnergy.size,Hodge.Setting.EnergyData.size,hb,
    eLpNorm_congr_ae ht,eLpNorm_congr_ae he,hv]
  exact Smooth.bounds h₁ h₂ (ha.2.trans (mul_le_mul_left hn _))
    (ha.1.trans (mul_le_mul_left hn _))
    (Face.cap_bounds D hc (v.value 0)).1 (Face.cap_bounds D hc (v.value 0)).2

end Weak

include hc in
theorem weak_energy (u : Base → ListSpace r) :
    energy s u ≤ ENNReal.ofReal (smoothCost (4*C₀) r) * D.energy u ∧
    D.energy u ≤ ENNReal.ofReal (smoothCost (4*C₀) r) * energy s u := by
  by_cases hn : Nonempty (D.EnergyData u)
  · obtain ⟨v⟩ := hn
    obtain ⟨d,hd⟩ := Weak.to_flat D hc v
    rw [Sharp.Euclidean.energy_of_ae hd,(D.sizes v).2]
    exact Weak.sizes D hc v hd.symm
  rw [Hodge.Setting.energy,dif_neg hn,Sharp.Euclidean.energy_outside (mt (Weak.domain D hc).mpr hn),
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (smoothCost_pos (4*C₀) r)).ne']
  exact ⟨le_rfl,le_rfl⟩

end Curvature.Optical.Massive.EnergySpace
