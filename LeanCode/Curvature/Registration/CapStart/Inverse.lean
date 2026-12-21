import Curvature.Registration.CompactInverse
import Curvature.Registration.SegmentJet.Charts
import Curvature.Registration.Graph.Differential

/-!
# One smooth clock chart around a compact set

Part 6, `st:fm034-2:cap-start`. After obtaining injectivity on
a neighborhood, glue local inverses on the relative image. Keeping
the full clock-chart data records the smooth coordinate extensions
on both sides of the endpoint.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion Model ClockChart)
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)
local notation "A₄" => 𝓘(ℝ,Model)


section Inverse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {J : Time.Domain} {t : M → ℝ} {f : M → Model}
    {p : M} {K O W : Set M}

private theorem agree_local_inverse [Nonempty M] (ho : IsOpen W) (hi : InjOn f W)
    (hp : p ∈ W) (c : ClockChart I J t p) (hc : ⇑c.e = f) :
    let e := hi.toPartialEquiv f W
    ∃ U : Set Model, IsOpen U ∧ f p ∈ U ∧
      ∀ y ∈ U, y ∈ J.carrier ×ˢ (univ : Set X) →
        y ∈ c.e.target ∧ y ∈ e.target ∧ e.symm y = c.e.symm y := by
  intro e
  have hm := ho.mem_nhds (show c.e.symm (c.e p) ∈ W by rwa [c.e.left_inv c.mem])
  have hv := (c.continuous_inv _ (c.e.map_source c.mem)).preimage_mem_nhdsWithin hm
  obtain ⟨V,hV,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hv
  obtain ⟨U,hU,hu,hpU⟩ := mem_nhds_iff.mp hV
  refine ⟨U ∩ c.W,hu.inter c.isOpen,by rw [← hc]; exact ⟨hpU,c.mem_W c.mem⟩,?_⟩
  intro y hy ht
  have hcy : y ∈ c.e.target := by rw [c.target]; exact ⟨hy.2,ht⟩
  have hw : c.e.symm y ∈ W := hs ⟨hU hy.1,hcy⟩
  have he : e (c.e.symm y) = y := by
    change f _ = y
    rw [← hc,c.e.right_inv hcy]
  exact ⟨hcy,he ▸ e.map_source hw,(congrArg e.symm he.symm).trans (e.left_inv hw)⟩

theorem compact_clock_chart (ho : IsOpen O) (hk : IsCompact K) (hs : K ⊆ O)
    (hi : InjOn f K) (hl : ∀ q ∈ O, ∃ c : ClockChart I J t q, ⇑c.e = f)
    (hp : p ∈ K) :
    ∃ c : ClockChart I J t p, ⇑c.e = f ∧ K ⊆ c.e.source ∧ c.e.source ⊆ O := by
  have hf : ContinuousOn f O := by
    intro q hq
    obtain ⟨c,hc⟩ := hl q hq
    rw [← hc]
    exact (c.continuous.continuousAt (c.open_source.mem_nhds c.mem)).continuousWithinAt
  have hloc : ∀ q ∈ K, ∃ U, IsOpen U ∧ q ∈ U ∧ InjOn f U := by
    intro q hq
    obtain ⟨c,hc⟩ := hl q (hs hq)
    exact ⟨_,c.open_source,c.mem,by rw [← hc]; exact c.e.injOn⟩
  obtain ⟨W,hw,hkw,hwo,hiw⟩ := compact_injective ho hk hs hf hi hloc
  letI : Nonempty M := ⟨p⟩
  let e := hiw.toPartialEquiv f W
  let D := J.carrier ×ˢ (univ : Set X)
  let V := interior (Dᶜ ∪ e.target)
  have heD : e.target ⊆ D := by
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨c,hc⟩ := hl q (hwo hq)
    have hm := c.e.map_source c.mem
    rw [c.target,hc] at hm
    exact hm.2
  have hv : e.target = V ∩ D := by
    refine subset_antisymm (subset_inter ?_ heD) (fun y hy =>
      (interior_subset hy.1).resolve_left (not_not.mpr hy.2))
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨c,hc⟩ := hl q (hwo hq)
    obtain ⟨U,hu,hqU,hsub⟩ := agree_local_inverse hw hiw hq c hc
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (hu.mem_nhds hqU) fun y hy =>
      or_iff_not_imp_left.mpr fun h => (hsub y hy (not_not.mp h)).2.1)
  have hinv : ContinuousOn e.symm e.target := by
    rintro _ ⟨q,hq,rfl⟩
    have hm := e.map_source (show q ∈ e.source from hq)
    obtain ⟨c,hc⟩ := hl q (hwo hq)
    obtain ⟨U,hu,hqU,hsub⟩ := agree_local_inverse hw hiw hq c hc
    have hq' := hsub _ hqU (heD hm)
    have hloc : e.target ∩ U ⊆ c.e.target := fun y hy => (hsub y hy.2 (heD hy.1)).1
    have h := (c.continuous_inv _ hq'.1).mono hloc
    refine (h.congr (fun y hy => (hsub y hy.2 (heD hy.1)).2.2) hq'.2.2).mono_of_mem_nhdsWithin ?_
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hqU))
  refine ⟨⟨e,hkw hp,hw,hf.mono hwo,hinv,V,isOpen_interior,hv,?_,?_,?_⟩,rfl,hkw,hwo⟩
  · intro q hq
    obtain ⟨c,hc⟩ := hl q (hwo hq)
    change (f q).1 = _
    rw [← hc,c.time _ c.mem]
  · intro q hq a ha
    obtain ⟨c,hc⟩ := hl q (hwo hq)
    obtain ⟨φ,U,hu,hqU,hφ,hval⟩ := c.forward q c.mem a ha
    obtain ⟨B,hb,hqB,hB⟩ := chart_neighbourhood ha hw hq
    refine ⟨φ,U ∩ B,hu.inter hb,⟨hqU,hqB⟩,hφ.mono inter_subset_left,fun z hz h => ?_⟩
    exact ⟨hB z hz h.2,(hval z hz h.1).2.trans (congrFun hc z)⟩
  · intro q hq a ha
    obtain ⟨c,hc⟩ := hl q (hwo hq)
    obtain ⟨φ,U,hu,hqU,hφ,hval⟩ := c.inverse q c.mem a ha
    obtain ⟨B,hb,hqB,hB⟩ := agree_local_inverse hw hiw hq c hc
    rw [hc] at hqU
    refine ⟨φ,U ∩ B,hu.inter hb,⟨hqU,hqB⟩,hφ.mono inter_subset_left,fun y hy h => ?_⟩
    obtain ⟨h₁,_,h₂⟩ := hB y h.2 (heD hy)
    rw [show e.symm y = c.e.symm y from h₂]
    exact hval y h₁ h.1

end Inverse

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M} {T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Y Z : M → Einstein.X} {G : Einstein.X → Chart.Form Einstein.X}
    {ν : Einstein.X → Einstein.X} {U₁ V : Set Einstein.X} {W K : Set M}
    (P : Physical I g J t F 0 T γ)

theorem Physical.registration_chart (hs : P.Smooth) (hY : ContMDiff I D₄ ∞ Y)
    (he : HasChartExtensions I D₄ Y) (h₀ : FutureAxis G ν U₁) (hr : R1 I g t Y G ν U₁ W)
    (hk : IsCompact K) (hkw : K ⊆ W) (hi : InjOn (coordinates t Y) K) {p : M} (hp : p ∈ K) :
    ∃ c : ClockChart I J t p, ⇑c.e = coordinates t Y ∧ K ⊆ c.e.source ∧ c.e.source ⊆ W :=
  compact_clock_chart hr.openSet hk hkw hi (fun q hq =>
    P.clock_inverse hs (spatial_extensions he) (P.coordinates_invertible hY h₀ (hr.atPoint q hq))) hp

end Curvature.Registration
