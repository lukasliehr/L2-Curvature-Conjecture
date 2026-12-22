import Curvature.Optical.Bootstrap.Energy.Cap
import Curvature.Optical.Bootstrap.Energy.Derivatives

/-!
# Energy in the common parallel frame

For `st:fd112-2:frame`, the section and planar definitions agree
on smooth fields of every tensor type. The bulk may be infinite,
and a finite bulk need not have finite initial half-order size.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold Real
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X time slab openSlab)
open Sharp.Frame (SlabField Smooth spatialField)
open Energy (entries time_entries time_weak space_weak grad grad_smooth space_size bulk_eq cap)
open Planar (Base strip)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s t K : ℝ} (H : Hodge.Setting s E M) (P : Planar.Geometry K s)
    (hγ : ∀ z ∈ strip s, (P.P z.1).g z.2 = H.γ z)
    (hc : ∀ z ∈ strip s, P.B z = H.A z)
    (he : ∀ z ∈ strip s, P.e z.1 z.2 = H.e z.1 z.2)
    {p q : ℕ} {F : SlabField p q}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

namespace Energy

include hγ hc he

theorem data_of_finite (hρ : P.Density) (hf : Smooth s F)
    (hb : P.two (P.Dt F) + P.two (spatialField (P.toSlab hρ) F) + P.two F < ⊤) :
    Nonempty (H.EnergyData (H.list F)) := by
  simp only [ENNReal.add_lt_top] at hb
  refine ⟨⟨H.list (H.Dt F),grad P (P.entries F),
    (P.mem_of_two hf hb.2).ae_eq (entries H P he F),
    (P.mem_of_two (P.Dt_regular hf) hb.1.1).ae_eq (time_entries H P hc he F),
    ⟨?_,(space_size H P hγ he hρ hf).trans_lt hb.1.2⟩,
    time_weak H P hc he hf,space_weak H P hγ he hf⟩⟩
  rw [Sharp.slab_closed]
  exact (grad_smooth P (P.smooth_entries hf)).continuousOn.aestronglyMeasurable
    (measurableSet_Icc.prod MeasurableSet.univ)

theorem planar_of_data (hρ : P.Density) (hf : Smooth s F) (v : H.EnergyData (H.list F)) :
    Nonempty (P.Bulk F) := by
  have hb := (bulk_eq H P hγ hc he hρ hf v).symm.trans_lt v.bulk_finite
  simp only [ENNReal.add_lt_top] at hb
  exact ⟨⟨P.Dt F,spatialField (P.toSlab hρ) F,
    P.weakTime_classical hf,P.weakSpace_classical hf,
    P.mem_of_two hf hb.2,P.mem_of_two (P.Dt_regular hf) hb.1.1,
    P.mem_of_two ((P.toSlab hρ).smooth_gradient hf) hb.1.2⟩⟩

omit hc in
theorem trace_eq (u : P.Bulk F) (v : H.EnergyData (H.list F)) :
    H.capSize (v.value 0) = u.traceSize := by
  have hv : v.value 0 = u.value 0 :=
    (v.timeValue.congr (entries H P he F).symm).unique u.timeValue P.time.1 H.initial
  rw [hv]
  exact cap H P hγ he (u.value 0)

theorem cap_classical (hρ : P.Density) (hf : Smooth s F) (v : H.EnergyData (H.list F)) :
    H.capSize (v.value 0) =
      (P.toSlab hρ).fractional (1/2) F (P.toSlab hρ).initialTime := by
  obtain ⟨u⟩ := planar_of_data H P hγ hc he hρ hf v
  exact (trace_eq H P hγ he u v).trans (u.traceSize_classical hρ hf)

theorem sizes (hρ : P.Density) (hf : Smooth s F) :
    H.E1 (H.list F) = P.two (P.Dt F) + P.two (spatialField (P.toSlab hρ) F) + P.two F ∧
    H.energy (H.list F) = P.energy F := by
  rw [P.energy_classical hρ hf]
  change _ ∧ H.energy (H.list F) =
    P.two (P.Dt F) + P.two (spatialField (P.toSlab hρ) F) + P.two F +
      (P.toSlab hρ).fractional (1/2) F (P.toSlab hρ).initialTime
  by_cases hn : Nonempty (H.EnergyData (H.list F))
  · obtain ⟨v⟩ := hn
    rw [(H.sizes v).1,(H.sizes v).2,Hodge.Setting.EnergyData.size,
      bulk_eq H P hγ hc he hρ hf v,cap_classical H P hγ hc he hρ hf v]
    exact ⟨rfl,rfl⟩
  have hi := not_lt.mp (mt (data_of_finite H P hγ hc he hρ hf) hn)
  rw [Hodge.Setting.E1,Hodge.Setting.energy,dif_neg hn,dif_neg hn,top_unique hi,top_add]
  exact ⟨rfl,rfl⟩

end Energy

include hγ hc he

theorem E1_eq (hP : P.Coordinates) (hf : Smooth s F) :
    H.E1 (H.list F) = P.two (P.Dt F) +
      P.two (spatialField (P.toSlab hP.density) F) + P.two F :=
  (Energy.sizes H P hγ hc he hP.density hf).1

theorem energy_eq (hP : P.Coordinates) (hf : Smooth s F) :
    H.energy (H.list F) = P.energy F :=
  (Energy.sizes H P hγ hc he hP.density hf).2

end Curvature.Optical.Bootstrap
