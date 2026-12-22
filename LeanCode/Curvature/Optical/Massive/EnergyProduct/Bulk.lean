import Curvature.Optical.Massive.EnergyProduct.Map
import Curvature.Optical.Massive.EnergySpace.Components
import Curvature.Optical.Planar.Bands

/-!
# The product's physical and Fourier slab norms

The Hodge time measure is the interval-subtype version of the
same restricted Lebesgue measure. Transfer the a.e. slice
representatives to that interval before applying the bulk sum.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.EnergyProduct

open Sharp (X Cutoff slab time)
open Sobolev (L2Class Hs)
open Heat.Parameter (Time completed)
open Hodge (intervalMeasure)
open Planar.Bands (norm_time map_dt restrict_measure realFourier)
open Fourier.ProductL2 (slice slice_of_ae)

abbrev Base := ℝ × X

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {s a : ℝ} (C : Cutoff) {f : Base → E}

def restrict (s : ℝ) (f : Base → E) (z : Time s × X) := f (z.1,z.2)

theorem ae_time {P : ℝ → Prop} (h : ∀ᵐ t ∂time s, P t) :
    ∀ᵐ t ∂intervalMeasure s, P t.val := by
  rw [← map_dt,(MeasurableEmbedding.subtype_coe measurableSet_Icc).ae_map_iff] at h
  exact h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem admissible {u : ℝ → L2Class 2 E}
    (hm : AEStronglyMeasurable f (slab s)) (he : ∀ᵐ t ∂time s, ⇑(u t) =ᵐ[volume] fun x => f (t,x)) :
    Admissible .two (restrict s f) (fun t => u t) :=
  ⟨hm.comp_quasiMeasurePreserving (restrict_measure s).quasiMeasurePreserving,
    fun _ => ae_time he,by simp⟩

theorem fourier_eq (hm : MemLp f 2 (slab s)) :
    Xq C .two (restrict s f) = realFourier C 2 s f := by
  rw [Xq_eq C (admissible hm.1 (EnergySpace.slice_ae hm))]
  refine tsum_congr fun j => ?_
  rw [T_two,eLpNorm_enorm,norm_time]
  rfl

theorem spatial_bulk {u : ℝ → Hs.realSpace a 2 E} (ha : 0 < a)
    (hm : AEStronglyMeasurable f (slab s)) (hu : MemLp u 2 (time s))
    (he : ∀ᵐ t ∂time s, ⇑(Hs.realPhysical ha.le (u t)) =ᵐ[volume] fun x => f (t,x)) :
    MemLp f 2 (slab s) ∧ eLpNorm f 2 (slab s) ≤ eLpNorm u 2 (time s) ∧
    Xq C .two (restrict s f) ≤ ENNReal.ofReal (Arrays.bulkCost a) * eLpNorm u 2 (time s) := by
  have hh : eLpNorm f 2 (slab s) ≤ eLpNorm u 2 (time s) := by
    rw [← Sharp.tx_two hm,Sharp.tx]
    refine eLpNorm_mono_enorm_ae ?_
    filter_upwards [he] with t ht
    rw [enorm_eq_self,← eLpNorm_congr_ae ht,← Lp.enorm_def,← ofReal_norm,Hs.realPhysical_norm,
      ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Hs.physical_norm_le _ _)
  refine ⟨⟨hm,hh.trans_lt hu.2⟩,hh,?_⟩
  let v := hu.1.mk u
  have hv : StronglyMeasurable[completed s] (fun t : Time s => v t) :=
    (hu.1.stronglyMeasurable_mk.comp_measurable measurable_subtype_coe).mono
      (Sharp.Interface.completed_le s)
  have he' : ∀ᵐ t ∂time s, ⇑(Hs.realPhysical ha.le (v t)) =ᵐ[volume] fun x => f (t,x) := by
    filter_upwards [hu.1.ae_eq_mk,he] with t ht hx
    rwa [show v t = u t from ht.symm]
  rw [eLpNorm_congr_ae hu.1.ae_eq_mk,norm_time]
  exact Arrays.real_bulk_Xq C ha hv (admissible (u := fun t => Hs.realPhysical ha.le (v t)) hm he')

end Curvature.Optical.Massive.EnergyProduct
