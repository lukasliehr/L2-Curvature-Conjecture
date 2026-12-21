import Curvature.Geometry.TimeCut.Basic
import Curvature.Geometry.TimeCut.Side

/-!
# A half-space chart domain around each retained point

In `st:finite-P1:cauchy-restriction`, an inherited endpoint retains the
whole ambient side. A new endpoint selects one side by the clock sign.
An interior point is translated into the open half-space.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.TimeCut
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {t : M → ℝ} {K J : Time.Domain}
    {p : M}

private theorem lower_near (ht : Continuous t) (hk : IsLeast K.carrier (t p)) :
    ∀ᶠ q in 𝓝 p, t q ∈ K.carrier ↔ t p ≤ t q := by
  obtain ⟨a,ha,b,hb,hab⟩ := K.proper
  have hp := (hk.2 ha).trans_lt hab
  filter_upwards [ht.continuousAt.preimage_mem_nhds (gt_mem_nhds hp)] with q hq
  exact ⟨fun h => hk.2 h,fun h => K.connected.out hk.1 hb ⟨h,le_of_lt hq⟩⟩

private theorem upper_near (ht : Continuous t) (hk : IsGreatest K.carrier (t p)) :
    ∀ᶠ q in 𝓝 p, t q ∈ K.carrier ↔ t q ≤ t p := by
  obtain ⟨a,ha,b,hb,hab⟩ := K.proper
  have hp := hab.trans_le (hk.2 hb)
  filter_upwards [ht.continuousAt.preimage_mem_nhds (lt_mem_nhds hp)] with q hq
  exact ⟨fun h => hk.2 h,fun h => K.connected.out ha hk.1 ⟨le_of_lt hq,h⟩⟩

private theorem inverse_near (c : Temporal.FlatChart I J t p) {P : M → Prop}
    (h : ∀ᶠ q in 𝓝 p, P q) :
    ∀ᶠ y in 𝓝 (c.e p), y ∈ c.e.target → P (c.e.symm y) := by
  have h' : ∀ᶠ q in 𝓝 (c.e.symm (c.e p)), P q := by rwa [c.e.left_inv c.mem]
  exact eventually_nhdsWithin_iff.mp ((c.continuous_inv _ (c.e.map_source c.mem)).eventually h')

structure Patch (I : ModelWithCorners ℝ E H) (J : Time.Domain) (t : M → ℝ)
    (K : Time.Domain) (p : Cut t K) where
  flat : Temporal.FlatChart I J t p.val
  ε : ℝ
  shift : ℝ
  sign : ε * ε = 1
  boundary : shift = 0 ↔ t p.val ∈ K.ends
  V : Set Temporal.Model
  isOpen : IsOpen V
  center : flat.e p.val ∈ V
  side : ∀ y ∈ V, 0 ≤ ε * y.1 + shift ↔ y ∈ flat.e.target ∧ t (flat.e.symm y) ∈ K.carrier

variable [FiniteDimensional ℝ E] {g : BilinearField I M}
    [∀ s : J, ChartedSpace X (Temporal.Leaf J t s)] (h : Temporal.Space I g J t)
    (hK : K.carrier ⊆ J.carrier)
include h hK

theorem side_near (p : M) (hp : t p ∈ K.carrier) (c : Temporal.FlatChart I J t p) :
    ∃ ε d : ℝ, ε * ε = 1 ∧ (d = 0 ↔ t p ∈ K.ends) ∧
      ∀ᶠ y in 𝓝 (c.e p), 0 ≤ ε * y.1 + d ↔ y ∈ c.e.target ∧ t (c.e.symm y) ∈ K.carrier := by
  have ht := h.slab.clock.continuous
  have hm := c.e.map_source c.mem
  rw [c.target] at hm
  have hw := c.isOpen.eventually_mem hm.1
  by_cases hj : t p ∈ J.ends
  · have hl : t p ∈ K.ends ∧ ∀ᶠ q in 𝓝 p, t q ∈ K.carrier := by
      rw [K.ends_iff]
      rcases (J.ends_iff _).mp hj with he|he
      · have hk : IsLeast K.carrier (t p) := ⟨hp,fun _ hy => he.2 (hK hy)⟩
        exact ⟨.inl hk,(lower_near ht hk).mono fun q hq => hq.mpr (he.2 (h.slab.values q))⟩
      · have hk : IsGreatest K.carrier (t p) := ⟨hp,fun _ hy => he.2 (hK hy)⟩
        exact ⟨.inr hk,(upper_near ht hk).mono fun q hq => hq.mpr (he.2 (h.slab.values q))⟩
    refine ⟨1,0,one_mul _,iff_of_true rfl hl.1,?_⟩
    filter_upwards [hw,inverse_near c hl.2] with y hy hq
    rw [and_iff_left_of_imp hq,c.target]
    simp [hj,hy]
  by_cases hk : t p ∈ K.ends
  · have hi := (I.isInteriorPoint_iff_not_isBoundaryPoint p).mpr (mt (h.boundary p).mp hj)
    obtain ⟨ε,V,hε,ho,hm,hV,hs⟩ := local_side c ht (no_extremum (h.slab.timelike p) hi) hj
    rcases (K.ends_iff _).mp hk with hl|hu
    · refine ⟨ε,0,hε,iff_of_true rfl hk,?_⟩
      filter_upwards [ho.eventually_mem hm,inverse_near c (lower_near ht hl)] with y hy hq
      rw [add_zero,and_iff_right (hV hy),hq (hV hy),(hs y hy).1]
    · refine ⟨-ε,0,by rw [neg_mul_neg,hε],iff_of_true rfl hk,?_⟩
      filter_upwards [ho.eventually_mem hm,inverse_near c (upper_near ht hu)] with y hy hq
      rw [add_zero,and_iff_right (hV hy),hq (hV hy),(hs y hy).2,neg_mul,neg_nonneg]
  have hi : t p ∈ interior K.carrier := by
    let s : K := ⟨t p,hp⟩
    change s.val ∈ interior K.carrier
    rw [K.interior_iff,K.mem_lowerEnd_iff,K.mem_upperEnd_iff,← not_or]
    exact mt (K.ends_iff _).mpr hk
  have ht' : ∀ᶠ q in 𝓝 p, t q ∈ K.carrier :=
    ht.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hi)
  have he : ∀ᶠ y in 𝓝 (c.e p), 0 < 1 * y.1 + 1 := by
    have hc : Continuous (fun y : Temporal.Model => 1 * y.1 + 1) := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simp [c.center]))
  refine ⟨1,1,one_mul _,iff_of_false one_ne_zero hk,?_⟩
  filter_upwards [hw,inverse_near c ht',he] with y hy hq he
  have hy' : y ∈ c.e.target := by rw [c.target]; exact ⟨hy,fun h' => (hj h').elim⟩
  exact iff_of_true he.le ⟨hy',hq hy'⟩

theorem patch_nonempty (p : Cut t K) : Nonempty (Patch I J t K p) := by
  obtain ⟨c⟩ := h.chart p.val
  obtain ⟨ε,d,hε,hd,hs⟩ := side_near h hK p.val p.property c
  obtain ⟨V,hV,ho,hp⟩ := mem_nhds_iff.mp hs
  exact ⟨⟨c,ε,d,hε,hd,V,ho,hp,fun _ hy => hV hy⟩⟩

end Curvature.TimeCut
