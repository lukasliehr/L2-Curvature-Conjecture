import Curvature.Optical.Massive.EnergySpace.Metric

/-!
# Changing the weak covector slot measurably in both directions

The matrices act pointwise on the derivative index, so the
identification holds on the actual closed slab, irrespective
of which representatives of the remaining slots are used.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Distributions Manifold Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab openSlab)
open Sharp.Frame (Leaf ListSpace Word)
open Sobolev (L2Class axis Gradient testD HasWeakDeriv)

variable {s C₀ h η : ℝ} (F : Family C₀ h η s) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def unframe (w : Base → Gradient 2 V) (z : Base) : Gradient 2 V :=
  WithLp.toLp 2 fun i => ∑ j, F.g z (axis i) (F.e z.1 z.2 j) • w z j

theorem frame_unframe (w : Base → Gradient 2 V) {z : Base} (hz : z ∈ Strip s) :
    frame F (unframe F w) z = w z := by
  let t : Heat.Parameter.Time s := ⟨z.1,hz.1⟩
  have he (i j) : F.g z (F.e z.1 z.2 i) (F.e z.1 z.2 j) = if i = j then 1 else 0 := by
    change F.g (t,z.2) (F.e t z.2 i) (F.e t z.2 j) = _
    rw [F.g_eq,F.e_eq]
    exact (F.slice t).ortho _ _ _
  have hs (i j) :
      (∑ k, F.e z.1 z.2 i k * F.g z (axis k) (F.e z.1 z.2 j)) = if i = j then 1 else 0 := by
    rw [← he]
    conv_rhs => lhs; rhs; rw [← Sobolev.sum_coord_axis (F.e z.1 z.2 i)]
    simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul]
  apply PiLp.ext
  intro i
  change (∑ k, F.e z.1 z.2 i k • unframe F w z k) = w z i
  simp only [unframe,WithLp.ofLp_toLp,Finset.smul_sum,← mul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul,hs]

private theorem matrix_measurable (A : Base → Fin 2 → Fin 2 → ℝ)
    (hc : ∀ i j, ContinuousOn (fun z => A z i j) (Strip s))
    {w : Base → Gradient 2 V} (hw : AEStronglyMeasurable w (slab s)) :
    AEStronglyMeasurable
      (fun z => (WithLp.toLp 2 fun i => ∑ j, A z i j • w z j : Gradient 2 V)) (slab s) := by
  have ha : AEStronglyMeasurable A (slab s) := by
    rw [slab,time,Measure.restrict_prod_eq_prod_univ]
    exact (continuousOn_pi.mpr fun i => continuousOn_pi.mpr (hc i)).aestronglyMeasurable
      (measurableSet_Icc.prod MeasurableSet.univ)
  have he : Continuous (fun z : (Fin 2 → Fin 2 → ℝ) × Gradient 2 V =>
      (WithLp.toLp 2 fun i => ∑ j, z.1 i j • z.2 j : Gradient 2 V)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      continuous_finsetSum _ fun j _ =>
        (by fun_prop))
  exact he.comp_aestronglyMeasurable (ha.prodMk hw)

theorem frame_mem {w : Base → Gradient 2 V} (hw : MemLp w 2 (slab s)) :
    MemLp (frame F w) 2 (slab s) := by
  refine ⟨?_,(frame_size F w).1.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hw.2)⟩
  exact matrix_measurable (fun z i j => F.e z.1 z.2 i j)
    (fun i j => (PiLp.continuous_apply 2 _ j).comp_continuousOn (F.smooth i).continuousOn) hw.1

theorem frame_unframe_ae (w : Base → Gradient 2 V) : frame F (unframe F w) =ᵐ[slab s] w :=
  (Measure.quasiMeasurePreserving_fst.ae
    (show ∀ᵐ t ∂time s, t ∈ Icc 0 s from ae_restrict_mem measurableSet_Icc)).mono
    fun _ hz => frame_unframe F w ⟨hz,mem_univ _⟩

theorem unframe_mem {w : Base → Gradient 2 V} (hw : MemLp w 2 (slab s)) :
    MemLp (unframe F w) 2 (slab s) := by
  have hh := (frame_size F (unframe F w)).2
  rw [eLpNorm_congr_ae (frame_unframe_ae F w)] at hh
  refine ⟨?_,hh.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hw.2)⟩
  exact matrix_measurable (fun z i j => F.g z (axis i) (F.e z.1 z.2 j))
    (fun i j => ((F.metric.clm_apply contDiffOn_const).clm_apply (F.smooth j)).continuousOn) hw.1

end Curvature.Optical.Massive.EnergySpace
