import Curvature.Geometry.NormalProduct.Global.Maximal
import Curvature.Introduction.CauchyRestriction.Clock
import Curvature.Geometry.Causal

/-!
# Inextendibility of a maximal normal orbit

For `st:main:normal-product`, a common time window for nearby states
allows continuation through any putative limit. One state of the
orbit in this neighbourhood suffices, by uniqueness on overlaps.
Applying the continuous clock to the limit then shows that its time
is an attained extremum. This argument covers finite and infinite
tails simultaneously.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ}
    {D D' : Set ℝ} {γ η : ℝ → M} {s : ℝ} {p q : M}

namespace Orbit

/-- Uniform local existence near a point, over the allowed side. -/
def Local (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (J : Time.Domain) (t : M → ℝ) : Prop :=
  ∀ p : M, ∃ W, Window J W ∧ t p ∈ W ∧
    ∀ᶠ q in 𝓝 p, t q ∈ W ∧ ∃ η, Orbit I g t W η ∧ η (t q) = q

theorem Local.through (hl : Local I g J t) (p : M) :
    ∃ (D : Set ℝ) (γ : ℝ → M), Through I g J t p D γ := by
  obtain ⟨W,hw,hm,hq⟩ := hl p
  obtain ⟨η,hη,he⟩ := hq.self_of_nhds.2
  exact ⟨W,η,hw,hm,he,hη⟩

namespace Maximal
variable {L : Time.Domain} (h : Maximal I g J t p L.carrier γ)

include h

theorem limit_time_mem (hl : Local I g J t) (hu : Agree I g t) {f : Filter L} [f.NeBot]
    (hq : Tendsto (fun u : L => γ u.val) f (𝓝 q)) : t q ∈ L.carrier := by
  obtain ⟨W,hw,hm,hnear⟩ := hl q
  obtain ⟨u,ht,η,hη,he⟩ := (hq.eventually hnear).exists
  rw [h.solution.level u u.property] at ht he
  exact (h.extend hu hw hη u.property ht he.symm).1 hm

theorem tendsto_time (ht : Continuous t) {f : Filter L}
    (hq : Tendsto (fun u : L => γ u.val) f (𝓝 q)) :
    Tendsto (fun u : L => u.val) f (𝓝 (t q)) :=
  (ht.continuousAt.tendsto.comp hq).congr fun u => h.solution.level _ u.property

variable [FiniteDimensional ℝ E] [∀ s : J, ChartedSpace X (Leaf J t s)] (hS : Space I g J t)
include hS

private theorem boundary_at (hs : s ∈ L.carrier) (hn : s ∉ interior L.carrier) :
    γ s ∈ I.boundary M := by
  rw [ModelWithCorners.boundary,mem_setOf,ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    hS.slab.interior,h.solution.level _ hs]
  intro hi
  have hh := h.window.near _ hs
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi)] at hh
  exact hn (mem_interior_iff_mem_nhds.mpr hh)

theorem lower (hl : Local I g J t) (hu : Agree I g t) :
    Causal.Lower (I.boundary M) L γ := by
  by_cases hn : ∃ q, Tendsto (fun u : L => γ u.val) atBot (𝓝 q)
  · obtain ⟨q,hq⟩ := hn
    have hh := h.tendsto_time hS.slab.clock.continuous hq
    have hm : IsLeast L.carrier (t q) :=
      ⟨h.limit_time_mem hl hu hq,fun r hr =>
        le_of_tendsto hh (eventually_le_atBot (⟨r,hr⟩ : L))⟩
    refine Or.inl ⟨t q,hm,h.boundary_at hS hm.1 ?_⟩
    intro hi
    obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hi)
    obtain ⟨r,har,hr⟩ := exists_between ha
    exact hr.not_ge (hm.2 (hs ⟨har,hr.trans hb⟩))
  · exact Or.inr hn

theorem upper (hl : Local I g J t) (hu : Agree I g t) :
    Causal.Upper (I.boundary M) L γ := by
  by_cases hn : ∃ q, Tendsto (fun u : L => γ u.val) atTop (𝓝 q)
  · obtain ⟨q,hq⟩ := hn
    have hh := h.tendsto_time hS.slab.clock.continuous hq
    have hm : IsGreatest L.carrier (t q) :=
      ⟨h.limit_time_mem hl hu hq,fun r hr =>
        ge_of_tendsto hh (eventually_ge_atTop (⟨r,hr⟩ : L))⟩
    refine Or.inl ⟨t q,hm,h.boundary_at hS hm.1 ?_⟩
    intro hi
    obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hi)
    obtain ⟨r,hr,hrb⟩ := exists_between hb
    exact hr.not_ge (hm.2 (hs ⟨ha.trans hr,hrb⟩))
  · exact Or.inr hn

theorem inextendible (hl : Local I g J t) (hu : Agree I g t) :
    Causal.Inextendible (I.boundary M) L γ :=
  ⟨h.lower hS hl hu,h.upper hS hl hu⟩

theorem full (hl : Local I g J t) (hu : Agree I g t)
    (hall : ∀ s ∈ J.carrier, Causal.Cauchy I g (normal I g t) (I.boundary M) t s) :
    L.carrier = J.carrier := by
  have hc : Causal.Curve I g (normal I g t) L γ :=
    Causal.normal_curve hS.slab.timelike h.solution.path h.solution.velocity
  refine Subset.antisymm h.window.subset ?_
  intro r hr
  obtain ⟨u,he,_⟩ := (hall r hr).future hc (h.inextendible hS hl hu)
  rw [← he,h.solution.level _ u.property]
  exact u.property

end Maximal
end Orbit
end Curvature.Temporal
