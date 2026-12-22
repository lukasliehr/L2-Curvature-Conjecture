import Curvature.Optical.Massive.EnergySpace.Leaf
import Curvature.Optical.Bootstrap.Energy.Derivatives
import Curvature.Optical.Planar.Scalarization

/-!
# Smooth fields in a planar chart

The weak Cartesian rule is the usual derivative of the moving list
with the connection correction removed. Both length comparisons
hold in the extended reals.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real ContDiff
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace.Smooth

open Sharp (X time slab openSlab)
open Sharp.Frame (Leaf Slab ListSpace Word SlabField spatialField)
open Sobolev (L2Class Hs Gradient axis)
open Heat.Parameter (Time)

variable {s K t : ℝ} (P : Planar.Geometry K s) (r : ℕ) {p q : ℕ} {F : SlabField p q}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def leaf (t : ℝ) : Leaf K :=
  if ht : t ∈ Icc 0 s then P.leaf t ht else P.initialLeaf

theorem leaf_eq (ht : t ∈ Icc 0 s) : leaf P t = P.leaf t ht := dif_pos ht

theorem omega (v : X) (j k : Fin 2) :
    ContinuousOn (fun z : Base => (leaf P z.1).omega z.2 v j k) (Strip s) := by
  have hd := Slab.spatial (f := fun t x => P.e t x k) P.time.1 (P.smooth k)
  have hc : ContinuousOn (fun _ : Base => v) (Strip s) := continuousOn_const
  refine ((P.metric.continuousOn.clm_apply ((hd.continuousOn.clm_apply hc).add
    ((P.christoffel.continuousOn.clm_apply hc).clm_apply (P.smooth k).continuousOn))).clm_apply
    (P.smooth j).continuousOn).congr ?_
  intro z hz
  dsimp only
  rw [leaf_eq P hz.1]
  rfl

theorem continuous :
    ContinuousOn (fun z : Base => matrix r (leaf P z.1) z.2) (Strip s) := by
  refine continuousOn_clm_apply.mpr fun u => continuousOn_iff_continuous_restrict.mpr ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun w => ?_))
  change Continuous (fun z : Strip s => matrix r (leaf P z.val.1) z.val.2 u i w)
  simp only [matrix_apply,Leaf.correction,Sharp.Frame.Slot.action_apply]
  exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    (omega P (axis i) _ _).restrict.mul continuous_const

def correction : Shift s (scale K r * K) (ListSpace r) where
  B z := matrix r (leaf P z.1) z.2
  continuous := continuous P r
  four t _ := matrix_four r (leaf P t)

def rows (P : Planar.Geometry K s) (F : SlabField p q) (z : Base) :=
  (leaf P z.1).rows (fun x => P.entries F (z.1,x)) z.2

theorem weak (hf : Sharp.Frame.Smooth s F) :
    (correction P (p+q)).Weak (P.entries F) (rows P F) := by
  intro i
  letI : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hh := P.smooth_entries hf
  refine (Sobolev.hasWeakDeriv_of_contDiffOn ((hh.mono Planar.open_subset).of_le (by simp))
    ((0,axis i) : Base)).congr EventuallyEq.rfl ?_
  filter_upwards [ae_restrict_mem (openSlab s).isOpen.measurableSet] with z hz
  have h := ClosedData.slice_fderiv (Planar.open_subset hz).1
    (hh.differentiableOn (by simp) _ (Planar.open_subset hz))
  rw [fderivWithin_of_mem_nhds (show ClosedData.cylinder 0 s X ∈ 𝓝 z from
    mem_of_superset ((openSlab s).isOpen.mem_nhds hz) Planar.open_subset)] at h
  change _ = (leaf P z.1).derivative (fun y => P.entries F (z.1,y)) z.2 (axis i) +
    (leaf P z.1).correction z.2 (axis i) (P.entries F z)
  rw [Leaf.derivative_apply,h.fderiv,sub_add_cancel]
  rfl

theorem rows_measurable (hf : Sharp.Frame.Smooth s F) :
    AEStronglyMeasurable (rows P F) (slab s) := by
  have hx := P.smooth_entries hf
  have hd := Slab.spatial (f := fun t x => P.entries F (t,x)) P.time.1 hx
  have hg : AEStronglyMeasurable (fun z : Base =>
      Sobolev.classicalGradient (fun x => P.entries F (z.1,x)) z.2) (slab s) := by
    rw [Sharp.slab_closed]
    exact ((contDiffOn_piLp 2).mpr fun i => hd.clm_apply
      (contDiffOn_const (c := axis i))).continuousOn.aestronglyMeasurable
        (measurableSet_Icc.prod MeasurableSet.univ)
  have hm : AEStronglyMeasurable (P.entries F) (slab s) := by
    rw [Sharp.slab_closed]
    exact hx.continuousOn.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  exact hg.sub ((correction P (p+q)).measurable hm)

theorem row_size (hρ : P.Density) (hf : Sharp.Frame.Smooth s F) :
    eLpNorm (rows P F) 2 (slab s) ≤ ENNReal.ofReal (√K) * P.two (spatialField (P.toSlab hρ) F) ∧
    P.two (spatialField (P.toSlab hρ) F) ≤ ENNReal.ofReal (√K) * eLpNorm (rows P F) 2 (slab s) := by
  let W := spatialField (P.toSlab hρ) F
  have hh (z : Base) (hz : z ∈ Strip s) :
      ‖rows P F z‖ ≤ √K * ‖P.magnitude W z‖ ∧ ‖P.magnitude W z‖ ≤ √K * ‖rows P F z‖ := by
    have hl : (P.leaf z.1 hz.1).gradLength (fun x => P.entries F (z.1,x)) z.2 =
        P.magnitude W z := ((P.leaf z.1 hz.1).gradLength_eq (hf.slice hz.1) z.2).trans
          (P.length_eq W hz.1 z.2).symm
    rw [rows,leaf_eq P hz.1,Real.norm_of_nonneg (show 0 ≤ P.magnitude W z from norm_nonneg _),← hl]
    exact (P.leaf z.1 hz.1).gradLength_bounds _ _
  exact ⟨eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((RaySup.mem_strip s).mono fun z hz => (hh z hz).1) _,
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((RaySup.mem_strip s).mono fun z hz => (hh z hz).2) _⟩

end Curvature.Optical.Massive.EnergySpace.Smooth
