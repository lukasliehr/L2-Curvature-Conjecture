import Curvature.Optical.ParallelFrame.Orientation.Chart
import Curvature.Optical.ClosedData.Volume

/-!
# Propagation of the given spacetime orientation

For `st:fd096-1:frame-evolution` the normalized four-volume is a
continuous sign on every time ray. The initial sign determines the
orientation also at the terminal cap. No assumption on the orientation
of the transported spatial chart enters the proof.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ParallelFrame

open Sharp (X)
open Sharp.Frame (Basis₂)
open NormalFoliation.OrientedVolume (timeFirst)
open ClosedData

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} {d : ClosedData 0 s E M} {x : ℝ × X → M} {u : ℝ}
    (P : Transported d univ x u) (o : d.Oriented) {e : ℝ → X → Basis₂}

open scoped Classical in
def signed (e : ℝ → X → Basis₂) (z : ℝ × X) :=
  if hz : z ∈ P.domain then
    d.volume o (P.Φ z) (P.mem hz) ![d.T (P.Φ z),d.V (P.Φ z),
      (0,P.Z z (e z.1 z.2 0)),(0,P.Z z (e z.1 z.2 1))]
  else 0

theorem signed_eq (e : ℝ → X → Basis₂) {z : ℝ × X} (hz : z ∈ strip s) :
    signed P o e z = d.volume o (P.Φ z) (P.mem ⟨hz,mem_univ _⟩) ![d.T (P.Φ z),d.V (P.Φ z),
      (0,P.Z z (e z.1 z.2 0)),(0,P.Z z (e z.1 z.2 1))] :=
  dif_pos (show z ∈ P.domain from ⟨hz,mem_univ _⟩)

theorem signed_continuous
    (he : ∀ i, ContinuousOn (fun q : ℝ × X => e q.1 q.2 i) (strip s)) :
    ContinuousOn (signed P o e) (strip s) := by
  intro z hz
  have hp (q) (hq : q ∈ strip s) : q ∈ P.domain := ⟨hq,mem_univ _⟩
  have hm := P.mem (hp _ hz)
  obtain ⟨ρ,hρ,hh⟩ := o.local_positive _ hm
  obtain ⟨hx,_⟩ := hh.self_of_nhdsWithin hm
  have hc : ContinuousOn P.Φ (strip s) :=
    continuousOn_fst.prodMk (P.continuous.mono (fun q hq => hp q hq))
  have ht : Tendsto P.Φ (𝓝[strip s] z) (𝓝[d.domain] (P.Φ z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc z hz, (eventually_mem_nhdsWithin).mono
      (fun q hq => P.mem (hp q hq))⟩
  apply (volumeIn_along P (timeFirst o.basis) hρ hz hx he).congr_of_eventuallyEq_of_mem _ hz
  filter_upwards [self_mem_nhdsWithin,ht.eventually hh] with q hq hq'
  obtain ⟨hqρ,ho⟩ := hq'
  rw [signed_eq P o e hq,d.volume_chart o hρ (P.mem (hp _ hq)) hqρ ho]
  unfold volumeIn columns
  rw [P.ZIn_apply hρ (hp _ hq) hqρ,P.ZIn_apply hρ (hp _ hq) hqρ]
  rfl

theorem oriented
    (he : ∀ i, ContinuousOn (fun q : ℝ × X => e q.1 q.2 i) (strip s))
    (ho : ∀ z ∈ strip s, ∀ i j,
      P.γ z (e z.1 z.2 i) (e z.1 z.2 j) = if i = j then 1 else 0)
    (hi : ∀ y, signed P o e (0,y) = 1) :
    ∀ z ∈ strip s, signed P o e z = 1 := by
  have hn (z) (hz : z ∈ strip s) : |signed P o e z| = 1 := by
    rw [signed_eq P o e hz]
    exact d.volume_frame o (P.mem ⟨hz,mem_univ _⟩) _ _
      ((ho z hz 0 0).trans (if_pos rfl)) ((ho z hz 1 1).trans (if_pos rfl))
      ((ho z hz 0 1).trans (if_neg (by decide)))
      (P.V_Z ⟨hz,mem_univ _⟩ _) (P.V_Z ⟨hz,mem_univ _⟩ _)
  intro z hz
  have hs : Convex ℝ (strip s) := (convex_Icc 0 s).prod convex_univ
  have h₀ : (0,z.2) ∈ strip s := ⟨left_mem_Icc.mpr d.lt.le,mem_univ _⟩
  rcases le_total (signed P o e z) 0 with h|h
  · obtain ⟨q,hq,hq'⟩ := hs.isPreconnected.intermediate_value hz h₀ (signed_continuous P o he)
      (show 0 ∈ Icc (signed P o e z) (signed P o e (0,z.2)) from
        ⟨h,zero_le_one.trans_eq (hi _).symm⟩)
    have hh := hn q hq
    rw [hq',abs_zero] at hh
    exact (zero_ne_one hh).elim
  exact (abs_of_nonneg h).symm.trans (hn z hz)

end Curvature.Optical.ParallelFrame
