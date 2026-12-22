import Curvature.Optical.CutTrace.Positive.Bulk
import Curvature.Sharp.EnergyEnvelope

/-!
# Euclidean weak gradients of the smooth frame components

The pointwise classical derivative is jointly continuous on the
closed slab. Its norm on almost every slice is bounded using the
first-order estimate on the physical list. Passage to the slab
requires no bound for an exceptional spatial derivative slice.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X time slab RealEnergy)
open Sharp.Frame (Leaf ListSpace SlabField Word Smooth Regular spatialGradient orderOne
  orderOne_nonneg)
open Sobolev (L2Class axis Hs classicalGradient)
open Planar (Base Geometry strip)
open scoped Sharp.Frame.Leaf
attribute [local instance] InnerProductSpace.complexToReal

variable {K s t η : ℝ} {p q : ℕ}

set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 750000

open Sharp.Frame (Slab)
open Sobolev (Gradient HasWeakDeriv)

variable {A : Geometry K s} {F : SlabField p q}

def listGradient (A : Geometry K s) (F : SlabField p q) (z : Base) :
    Gradient 2 (ListSpace (p+q)) :=
  classicalGradient (fun x => A.entries F (z.1,x)) z.2

theorem gradient_measurable (A : Geometry K s) (hf : Smooth s F) :
    AEStronglyMeasurable (listGradient A F) (slab s) := by
  have hd := (Slab.spatial (f := fun t x => A.entries F (t,x)) A.time.1
    (A.smooth_entries hf)).continuousOn
  have hc : ContinuousOn (listGradient A F) (strip s) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ListSpace (p+q))).comp_continuousOn
      (continuousOn_pi.mpr fun _ => hd.clm_apply continuousOn_const)
  rw [Sharp.slab_closed]
  exact hc.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)

theorem gradient_weak (A : Geometry K s) (hf : Smooth s F) (i : Fin 2) :
    HasWeakDeriv volume (Sharp.openSlab s) [(0,axis i)] (A.entries F)
      (fun z => listGradient A F z i) := by
  letI : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hc := (A.smooth_entries hf).mono Planar.open_subset
  have h := Sobolev.hasWeakDeriv_of_contDiffOn (μ := volume) (Ω := Sharp.openSlab s)
    (hc.of_le (by simp)) ((0,axis i) : Base)
  refine h.congr EventuallyEq.rfl ?_
  filter_upwards [ae_restrict_mem (Sharp.openSlab s).isOpen.measurableSet] with z hz
  have hd := (hc.contDiffAt ((Sharp.openSlab s).isOpen.mem_nhds hz)).differentiableAt (by simp)
  have he := (hasFDerivAt_const (𝕜 := ℝ) (c := z.1) z.2).prodMk (hasFDerivAt_id _)
  have hh := hd.hasFDerivAt.comp (f := fun x => (z.1,x)) z.2 he
  exact (DFunLike.congr_fun hh.fderiv (axis i)).symm

theorem derivative_slice {f : X → ListSpace p} (hf : ContDiff ℝ ∞ f)
    {a : Hs.realSpace 1 2 (ListSpace p)} (he : ⇑(Hs.realPhysical zero_le_one a) =ᵐ[volume] f) :
    eLpNorm (classicalGradient f) 2 volume ≤ ENNReal.ofReal ‖a‖ := by
  have hv : ⇑(Sharp.Frame.Physical.grad a) =ᵐ[volume] classicalGradient f :=
    (Sharp.Frame.Physical.classical hf he).mono fun _ h => PiLp.ext h
  have hn : ‖Sharp.Frame.Physical.grad a‖ ≤ ‖a‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [Hs.real_norm_one_sq (Sharp.Frame.Physical.weak a)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [← eLpNorm_congr_ae hv,← Lp.enorm_def,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hn

theorem gradient_bound (hf : Smooth s F) (u : A.Bulk F) :
    eLpNorm (listGradient A F) 2 (slab s) ≤ eLpNorm (control A F) 2 (time s) := by
  rw [← Sharp.tx_two (gradient_measurable A hf)]
  apply eLpNorm_mono_enorm_ae
  filter_upwards [almost_first hf u,ae_restrict_mem measurableSet_Icc] with t he ht
  obtain ⟨a,ha,hb⟩ := he
  have hs : ContDiff ℝ ∞ (fun x => A.entries F (t,x)) :=
    contDiffOn_univ.mp ((A.smooth_entries hf).comp (f := fun x => (t,x))
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht,hx⟩)
  rw [enorm_eq_self,Real.enorm_of_nonneg (control_nonneg _ _ _)]
  exact (derivative_slice hs ha).trans (ENNReal.ofReal_le_ofReal hb)

theorem list_energy (hf : Smooth s F) (u : A.Bulk F) :
    ∃ a : RealEnergy s (ListSpace (p+q)),
      A.entries F =ᵐ[slab s] a.v ∧ A.entries u.dt =ᵐ[slab s] a.dt ∧
      listGradient A F =ᵐ[slab s] a.dx ∧ EqOn a.value u.value (Icc 0 s) := by
  have hm : MemLp (listGradient A F) 2 (slab s) :=
    ⟨gradient_measurable A hf,(gradient_bound hf u).trans_lt (control_bound hf u).1.2⟩
  obtain ⟨a,hv,ht,hx⟩ := RealEnergy.of_weak A.time.1 u.value_mem u.time_mem hm u.weak_entries
    (gradient_weak A hf)
  exact ⟨a,hv,ht,hx,a.value_unique u.value_continuous
    (u.value_ae.trans (Sharp.Euclidean.slice_congr hv))⟩

end Curvature.Optical.CutTrace
