import Curvature.Optical.Bootstrap.Energy.Parts
import Curvature.Optical.Bootstrap.Energy.Weak
import Curvature.Optical.ParallelFrame.RaySup.Basic

/-!
# Identification of the two weak derivatives for smooth fields

For `st:fd112-2:frame`, the weak gradient and time derivative of
the transported component list are determined on the open slab by
local tests. Their lengths agree with the classical tensor lengths.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Energy

open Sharp (X time slab openSlab)
open Sharp.Frame (Leaf ListSpace SlabField Slab Smooth frameGradient basis)
open Hodge (Components Gradient)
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

include he

theorem entries (F : SlabField p q) : P.entries F =ᵐ[slab s] H.list F := by
  filter_upwards [RaySup.mem_strip s] with z hz
  rw [Planar.Geometry.entries,Hodge.Setting.list,he z hz]

include hc in
theorem time_entries (F : SlabField p q) :
    P.entries (P.Dt F) =ᵐ[slab s] H.list (H.Dt F) := by
  refine (entries H P he _).trans ?_
  filter_upwards [RaySup.mem_strip s] with z hz
  apply congrArg (Sharp.Frame.components (H.e z.1 z.2) p q)
  change SectionCurl.Dt (Icc 0 s) P.B F z = SectionCurl.Dt (Icc 0 s) H.A F z
  rw [SectionCurl.Dt,SectionCurl.Dt,hc z hz]

include hc in
theorem time_weak (hf : Smooth s F) :
    Hodge.WeakTime s (H.list F) (H.list (H.Dt F)) :=
  Sobolev.HasWeakDeriv.congr (P.weak_time_entries (P.weakTime_classical hf))
    (by rw [← Sharp.slab_open]; exact entries H P he F)
    (by rw [← Sharp.slab_open]; exact time_entries H P hc he F)

include hγ

theorem space_weak (hf : Smooth s F) :
    H.WeakGradient (H.list F) (grad P (P.entries F)) :=
  (weak_space H P hγ he (P.smooth_entries hf)).congr (entries H P he F) EventuallyEq.rfl

theorem space_length (hρ : P.Density) (hf : Smooth s F) (ht : t ∈ Icc 0 s) (x : X) :
    ‖grad P (P.entries F) (t,x)‖ =
    P.magnitude (Sharp.Frame.spatialField (P.toSlab hρ) F) (t,x) := by
  rw [grad_eq H P hγ he _ ht,← gradLength H P hγ he ht,P.length_eq _ ht]
  exact (P.leaf t ht).gradLength_eq (hf.slice ht) x

theorem space_size (hρ : P.Density) (hf : Smooth s F) :
    eLpNorm (grad P (P.entries F)) 2 (slab s) =
      P.two (Sharp.Frame.spatialField (P.toSlab hρ) F) := by
  rw [← eLpNorm_norm]
  exact eLpNorm_congr_ae ((RaySup.mem_strip s).mono fun z hz =>
    space_length H P hγ he hρ hf hz.1 z.2)

theorem space_unique (hf : Smooth s F) (v : H.EnergyData (H.list F)) :
    v.dx =ᵐ[slab s] grad P (P.entries F) := by
  refine v.space_weak.unique_local (space_weak H P hγ he hf) ?_ ?_
  · have hm := v.space_mem
    rw [Sharp.slab_open] at hm
    exact locallyIntegrableOn_of_locallyIntegrable_restrict (hm.locallyIntegrable (by norm_num))
  exact ((grad_smooth P (P.smooth_entries hf)).continuousOn.mono
    Planar.open_subset).locallyIntegrableOn (openSlab s).isOpen.measurableSet

include hc

theorem bulk_eq (hρ : P.Density) (hf : Smooth s F) (v : H.EnergyData (H.list F)) :
    v.bulk = P.two (P.Dt F) +
      P.two (Sharp.Frame.spatialField (P.toSlab hρ) F) + P.two F := by
  have ht : v.dt =ᵐ[slab s] H.list (H.Dt F) := by
    rw [Sharp.slab_open]
    exact Sobolev.HasWeakDeriv.unique v.time_weak (time_weak H P hc he hf)
  rw [Hodge.Setting.EnergyData.bulk,eLpNorm_congr_ae (entries H P he F).symm,
    eLpNorm_congr_ae (space_unique H P hγ he hf v),space_size H P hγ he hρ hf,
    eLpNorm_congr_ae (ht.trans (time_entries H P hc he F).symm),← P.two_eq,← P.two_eq]
  ac_rfl

end Curvature.Optical.Bootstrap.Energy
