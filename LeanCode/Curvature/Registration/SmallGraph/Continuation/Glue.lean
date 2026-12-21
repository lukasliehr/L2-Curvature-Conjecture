import Curvature.Registration.SmallGraph.Continuation.Basic

/-!
# Gluing branches down to the infimum of their starting times

There is no need to evaluate any individual branch at its lower
endpoint. Every point strictly above the infimum has a relative
neighbourhood in the domain of some branch, including at the top.
The same local isometry condition holds on the union of the original
open neighbourhoods.

See `st:fe001-1:graphs`.
-/

open Filter Set Metric
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration.SmallGraph

open Harmonic (X)
open Temporal (Model)
open Scalar (Target)

variable {E B M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace B] [TopologicalSpace M] [ChartedSpace B M]
    {I : ModelWithCorners ℝ E B} {g : BilinearField I M}
    {t : M → ℝ} {Y : M → Target} {G : Target → Chart.Form Target}
    {N₀ : Target → Target} {U₁ : Set Target} {H : Set M} {pstar : X → M}
    {b c T : ℝ} {ψ φ : Model → M} {η κ : Model → ℝ} {z : Model}

private theorem domain_near (hz : z ∈ graphDomain c T (radius 4 5 T)) (b : ℝ) :
    graphDomain c T (radius 4 5 T) ∈ 𝓝[graphDomain b T (radius 4 5 T)] z := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((isOpen_Ioi.preimage continuous_fst).mem_nhds hz.1.1)] with y hy hy'
  exact ⟨⟨hy',hy.1.2⟩,hy.2⟩

private theorem paste (hc : b ∈ Ico 0 T)
    (hcover : ∀ z ∈ graphDomain b T (radius 4 5 T),
      ∃ c φ κ, Branch I g t Y G N₀ U₁ H pstar c T φ κ ∧ z ∈ graphDomain c T (radius 4 5 T))
    (he : ∀ z c φ κ, Branch I g t Y G N₀ U₁ H pstar c T φ κ →
      z ∈ graphDomain c T (radius 4 5 T) → ψ z = φ z ∧ η z = κ z) :
    Branch I g t Y G N₀ U₁ H pstar b T ψ η := by
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,hc,?_,?_⟩
  · intro z hz
    obtain ⟨c,φ,κ,h,hm⟩ := hcover z hz
    have hu := domain_near hm b
    exact ((h.continuous _ hm).mono_of_mem_nhdsWithin hu).congr_of_eventuallyEq_of_mem
      (mem_of_superset hu (fun y hy => (he y c φ κ h hy).1)) hz
  · intro z hz
    obtain ⟨c,φ,κ,h,hm⟩ := hcover z hz
    have hu := domain_near hm b
    exact ((h.height_continuous _ hm).mono_of_mem_nhdsWithin hu).congr_of_eventuallyEq_of_mem
      (mem_of_superset hu (fun y hy => (he y c φ κ h hy).2)) hz
  · intro z hz
    obtain ⟨c,φ,κ,h,hm⟩ := hcover z hz
    rw [(he z c φ κ h hm).1,h.time z hm]
  · intro z hz
    obtain ⟨c,φ,κ,h,hm⟩ := hcover z hz
    rw [(he z c φ κ h hm).1,(he z c φ κ h hm).2,h.value z hm]
  · let S := {W : Set M | R1 I g t Y G N₀ U₁ W}
    refine ⟨⋃₀ S,⟨isOpen_sUnion (fun _ hw => (show R1 I g t Y G N₀ U₁ _ from hw).openSet),?_⟩,?_⟩
    · intro p hp
      obtain ⟨W,hw,hm⟩ := mem_sUnion.mp hp
      exact (show R1 I g t Y G N₀ U₁ W from hw).atPoint _ hm
    · intro z hz
      obtain ⟨c,φ,κ,h,hm⟩ := hcover z hz
      obtain ⟨W,hw,hW⟩ := h.registration
      rw [(he z c φ κ h hm).1]
      exact mem_sUnion.mpr ⟨W,hw,hW hm⟩
  · intro x hx
    obtain ⟨c,φ,κ,h,hm⟩ := hcover (T,x) ⟨⟨hc.2,le_rfl⟩,hx⟩
    exact (he _ _ _ _ h hm).2.trans (h.terminal x hx)
  · intro x hx
    obtain ⟨c,φ,κ,h,hm⟩ := hcover (T,x) (top_mem hc.2 hx)
    exact (he _ _ _ _ h hm).1.trans (h.top x hx)
  · intro z hz
    obtain ⟨c,φ,κ,h,hm⟩ := hcover z hz
    rw [(he z c φ κ h hm).1]
    exact h.margin hm

/-- A branch with least starting time, before invoking the crossing theorem. -/
theorem least_branch [T2Space M]
    (hlocal : ∀ p : M, R1At I g t Y G N₀ U₁ p → ∃ U ∈ 𝓝 p, InjOn (coordinates t Y) U)
    (hstart : ∃ b ψ η, Branch I g t Y G N₀ U₁ H pstar b T ψ η) :
    ∃ b ψ η, Branch I g t Y G N₀ U₁ H pstar b T ψ η ∧
      ∀ c φ κ, Branch I g t Y G N₀ U₁ H pstar c T φ κ → b ≤ c := by
  classical
  let S := {c : ℝ | ∃ φ κ, Branch I g t Y G N₀ U₁ H pstar c T φ κ}
  obtain ⟨a,φ₀,κ₀,h₀⟩ := hstart
  have ha : a ∈ S := ⟨φ₀,κ₀,h₀⟩
  have hs : S.Nonempty := ⟨a,ha⟩
  have hl : 0 ∈ lowerBounds S := by
    rintro c ⟨φ,κ,h⟩
    exact h.lower.1
  let b := sInf S
  have hb : b ∈ Ico 0 T :=
    ⟨le_csInf hs hl,(csInf_le (show BddBelow S from ⟨0,hl⟩) ha).trans_lt h₀.lower.2⟩
  have hcover (z) (hz : z ∈ graphDomain b T (radius 4 5 T)) :
      ∃ c φ κ, Branch I g t Y G N₀ U₁ H pstar c T φ κ ∧ z ∈ graphDomain c T (radius 4 5 T) := by
    obtain ⟨c,⟨φ,κ,h⟩,hc⟩ := exists_lt_of_csInf_lt hs hz.1.1
    exact ⟨c,φ,κ,h,⟨hc,hz.1.2⟩,hz.2⟩
  have pick (z : Model) : ∃ (p : M) (r : ℝ), ∀ c φ κ, Branch I g t Y G N₀ U₁ H pstar c T φ κ →
      z ∈ graphDomain c T (radius 4 5 T) → p = φ z ∧ r = κ z := by
    by_cases hz : ∃ c φ κ, Branch I g t Y G N₀ U₁ H pstar c T φ κ ∧
        z ∈ graphDomain c T (radius 4 5 T)
    · obtain ⟨c,φ,κ,h,hm⟩ := hz
      exact ⟨φ z,κ z,fun _ _ _ k hk => agree hlocal h k hm hk⟩
    exact ⟨φ₀ z,κ₀ z,fun c φ κ k hk => (hz ⟨c,φ,κ,k,hk⟩).elim⟩
  choose ψ η he using pick
  exact ⟨b,ψ,η,paste hb hcover he,fun c φ κ h => csInf_le ⟨0,hl⟩ (show c ∈ S from ⟨φ,κ,h⟩)⟩

end Curvature.Registration.SmallGraph
