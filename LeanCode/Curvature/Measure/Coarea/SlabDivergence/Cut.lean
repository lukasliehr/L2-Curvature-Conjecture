import Curvature.Measure.Coarea.SlabDivergence.Flat
import Curvature.Measure.Coarea.Temporal.Measures
import Curvature.Geometry.TimeCut.Leaf.Atlas
import Curvature.Geometry.TimeCut.Metric
import Curvature.Geometry.TimeCut

/-!
# The compact slab as a manifold with boundary

Step 1 of `st:coarea:slab-divergence`. The flat charts of a C¹ clock give a
half-space atlas on `M[t₁,t₂]` whose boundary is the union of the caps. In
the chart at a cap point the cap is the face `z₀ = 0`, and the remaining
coordinates form a chart of the given level. The restricted slab is again a
temporal slab, and its volume is the restriction of the ambient volume.
-/

open Filter Set Manifold Module IsManifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
noncomputable section

namespace Curvature.Coarea.TemporalSlab

open Harmonic (X)
open Temporal (FlatChart)
open TimeCut (Cut Patch Family pack)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

section Side

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {t : M → ℝ} {K J : Time.Domain} {p : M}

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

private theorem inverse_near (c : FlatChart I J t p) {P : M → Prop} (h : ∀ᶠ q in 𝓝 p, P q) :
    ∀ᶠ y in 𝓝 (c.e p), y ∈ c.e.target → P (c.e.symm y) := by
  have h' : ∀ᶠ q in 𝓝 (c.e.symm (c.e p)), P q := by rwa [c.e.left_inv c.mem]
  exact eventually_nhdsWithin_iff.mp ((c.continuous_inv _ (c.e.map_source c.mem)).eventually h')

private theorem side_near [FiniteDimensional ℝ E] {g : BilinearField I M} (ht : Continuous t)
    (hv : ∀ q, t q ∈ J.carrier) (hs : ∀ q, clockSquare I g t q < 0)
    (hb : ∀ q, I.IsBoundaryPoint q ↔ t q ∈ J.ends) (hK : K.carrier ⊆ J.carrier)
    (hp : t p ∈ K.carrier) (c : FlatChart I J t p) :
    ∃ ε d : ℝ, ε * ε = 1 ∧ (d = 0 ↔ t p ∈ K.ends) ∧
      ∀ᶠ y in 𝓝 (c.e p), 0 ≤ ε * y.1 + d ↔ y ∈ c.e.target ∧ t (c.e.symm y) ∈ K.carrier := by
  have hm := c.e.map_source c.mem
  rw [c.target] at hm
  have hw := c.isOpen.eventually_mem hm.1
  by_cases hj : t p ∈ J.ends
  · have hl : t p ∈ K.ends ∧ ∀ᶠ q in 𝓝 p, t q ∈ K.carrier := by
      rw [K.ends_iff]
      rcases (J.ends_iff _).mp hj with he|he
      · have hk : IsLeast K.carrier (t p) := ⟨hp,fun _ hy => he.2 (hK hy)⟩
        exact ⟨.inl hk,(lower_near ht hk).mono fun q hq => hq.mpr (he.2 (hv q))⟩
      · have hk : IsGreatest K.carrier (t p) := ⟨hp,fun _ hy => he.2 (hK hy)⟩
        exact ⟨.inr hk,(upper_near ht hk).mono fun q hq => hq.mpr (he.2 (hv q))⟩
    refine ⟨1,0,one_mul _,iff_of_true rfl hl.1,?_⟩
    filter_upwards [hw,inverse_near c hl.2] with y hy hq
    rw [and_iff_left_of_imp hq,c.target]
    simp [hj,hy]
  by_cases hk : t p ∈ K.ends
  · have hi := (I.isInteriorPoint_iff_not_isBoundaryPoint p).mpr (mt (hb p).mp hj)
    obtain ⟨ε,V,hε,ho,hm,hV,hs⟩ := TimeCut.local_side c ht (TimeCut.no_extremum (hs p) hi) hj
    rcases (K.ends_iff _).mp hk with hl|hu
    · refine ⟨ε,0,hε,iff_of_true rfl hk,?_⟩
      filter_upwards [ho.eventually_mem hm,inverse_near c (lower_near ht hl)] with y hy hq
      rw [add_zero,and_iff_right (hV hy),hq (hV hy),(hs y hy).1]
    · refine ⟨-ε,0,by rw [neg_mul_neg,hε],iff_of_true rfl hk,?_⟩
      filter_upwards [ho.eventually_mem hm,inverse_near c (upper_near ht hu)] with y hy hq
      rw [add_zero,and_iff_right (hV hy),hq (hV hy),(hs y hy).2,neg_mul,neg_nonneg]
  have hi : t p ∈ _root_.interior K.carrier := by
    let s : K := ⟨t p,hp⟩
    change s.val ∈ _root_.interior K.carrier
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

end Side

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {K J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace X (P r)]
    {j : ∀ r, P r → M} (h : TemporalSlab (V := X) I g J t P j) (hK : K.carrier ⊆ J.carrier)

include h in
theorem boundary_ends (p : M) : I.IsBoundaryPoint p ↔ t p ∈ J.ends := by
  rw [h.boundary,J.ends_iff]
  let r : J := ⟨t p,h.values p⟩
  have he := J.interior_iff r
  rw [J.mem_lowerEnd_iff,J.mem_upperEnd_iff,← not_or] at he
  change t p ∈ _root_.interior J.carrier ↔ _ at he
  rw [Set.mem_sdiff,he,not_not]
  exact and_iff_right (h.values p)

/-- A level of the slab as a level of the restricted slab. -/
def cutLevel (s : K) (x : P (K.inclusion hK s)) : Cut t K :=
  ⟨j _ x,by rw [mem_preimage,h.level]; exact s.property⟩

variable [IsManifold I ∞ M] [∀ r, IsManifold S ∞ (P r)]
    (hatlas : HasChartExtensions I I (id : M → M))

include h hK hatlas in
private theorem level_patch (p : Cut t K) : ∃ Q : Patch I J t K p, ∀ r x, j r x = p.val →
    ∃ χ ∈ maximalAtlas S ∞ (P r), x ∈ χ.source ∧ χ.source = j r ⁻¹' Q.flat.e.source ∧
      ∀ q ∈ χ.source, Q.flat.e (j r q) = (0,χ q) := by
  obtain ⟨r₀,x₀,hx₀⟩ : ∃ r₀ x₀, j r₀ x₀ = p.val := by
    let r₀ : J := ⟨t p.val,h.values p.val⟩
    obtain ⟨x₀,hx₀⟩ : p.val ∈ range (j r₀) := by rw [h.levels]; rfl
    exact ⟨r₀,x₀,hx₀⟩
  obtain ⟨p,hp⟩ := p
  obtain rfl : j r₀ x₀ = p := hx₀
  obtain ⟨c,χ,hχ,hx,hs,he⟩ := h.flatten hatlas r₀ x₀
  obtain ⟨ε,d,hε,hd,hn⟩ := side_near h.clock.continuous h.values h.timelike h.boundary_ends hK hp c
  obtain ⟨V,hV,ho,hm⟩ := _root_.mem_nhds_iff.mp hn
  refine ⟨⟨c,ε,d,hε,hd,V,ho,hm,fun _ hy => hV hy⟩,fun r x hr => ?_⟩
  obtain rfl : r = r₀ := Subtype.ext (by
    rw [← h.level r x]
    exact (congrArg t hr).trans (h.level r₀ x₀))
  obtain rfl := (h.embedding _).injective hr
  exact ⟨χ,hχ,hx,hs,he⟩

/-- The half-space charts of the slab at the caps are flat over charts of the levels. -/
def CapCharts (C : TimeCut.Structure I t K) : Prop :=
  letI := C.charts
  ∀ (s : K), s.val ∈ K.ends → ∀ x : P (K.inclusion hK s),
    (∃ χ ∈ maximalAtlas S ∞ (P (K.inclusion hK s)),
      χ.source = h.cutLevel hK s ⁻¹' (extChartAt R (h.cutLevel hK s x)).source ∧
      ∀ q ∈ χ.source, extChartAt R (h.cutLevel hK s x) (h.cutLevel hK s q) = pack (0,χ q)) ∧
    ∀ z ∈ (extChartAt R (h.cutLevel hK s x)).source,
      extChartAt R (h.cutLevel hK s x) z 0 = 0 → t z.val = s.val

include hatlas in
/-- The restriction to a smaller time interval is a manifold with boundary the caps. -/
theorem exists_cut : ∃ C : TimeCut.Structure I t K, h.CapCharts hK C := by
  choose Q hQ using h.level_patch hK hatlas
  let A : Family I J t K := Q
  refine ⟨⟨A.charts,A.manifold,A.transitions,A.extensions,A.forward,A.inclusion_smooth,
    A.inclusion_invertible h.dimension,A.boundary⟩,?_⟩
  letI := A.charts
  intro s hs x
  let a := h.cutLevel hK s x
  have hd : (Q a).shift = 0 := (Q a).boundary.mpr (by
    rw [show t a.val = s.val from h.level _ x]
    exact hs)
  have hz (z : Cut t K) (hz : z ∈ (extChartAt R a).source) :
      extChartAt R a z = pack ((Q a).ε * ((Q a).flat.e z.val).1,((Q a).flat.e z.val).2) := by
    rw [A.coordinate a z hz]
    change pack ((Q a).ε * _ + (Q a).shift,_) = _
    rw [hd,add_zero]
  refine ⟨?_,fun z hz' h₀ => ?_⟩
  · obtain ⟨χ,hχ,-,hsrc,he⟩ := hQ a _ x rfl
    let U := χ.source ∩ χ ⁻¹' ((fun y : X => ((0:ℝ),y)) ⁻¹' (Q a).V)
    have hU : IsOpen U := χ.isOpen_inter_preimage
      ((Q a).isOpen.preimage (by fun_prop : Continuous fun y : X => ((0:ℝ),y)))
    have hsU : (χ.restr U).source = U := by
      rw [χ.restr_source,hU.interior_eq]
      exact inter_eq_right.mpr inter_subset_left
    have hsrc' : U = h.cutLevel hK s ⁻¹' (extChartAt R a).source := by
      ext q
      rw [mem_preimage,extChartAt_source]
      change q ∈ χ.source ∧ (0,χ q) ∈ (Q a).V ↔
        j _ q ∈ (Q a).flat.e.source ∧ (Q a).flat.e (j _ q) ∈ (Q a).V
      have hq : q ∈ χ.source ↔ j _ q ∈ (Q a).flat.e.source := by rw [hsrc]; rfl
      rw [hq]
      exact and_congr_right fun h' => by rw [he q (hq.mpr h')]
    refine ⟨χ.restr U,restr_mem_maximalAtlas (contDiffGroupoid ∞ S) hχ hU,hsU.trans hsrc',
      fun q hq => ?_⟩
    rw [hsU] at hq
    rw [hz _ (by rw [hsrc'] at hq; exact hq)]
    change pack (_ * ((Q a).flat.e (j _ q)).1,((Q a).flat.e (j _ q)).2) = pack (0,χ q)
    rw [he q hq.1,mul_zero]
  · rw [hz z hz'] at h₀
    change (Q a).ε * _ = 0 at h₀
    have hε : (Q a).ε ≠ 0 := fun h' => by simpa [h'] using (Q a).sign
    have hs' : z ∈ (Q a).source := by rwa [extChartAt_source] at hz'
    exact (((Q a).flat.level _ hs'.1).mpr ((mul_eq_zero.mp h₀).resolve_left hε)).trans (h.level _ x)

omit [∀ r, IsManifold S ∞ (P r)] in
/-- The restricted slab is a temporal slab with the given levels. -/
theorem cut (C : TimeCut.Structure I t K) : letI := C.charts
    TemporalSlab (V := X) R (C.metric g) K (t ∘ Subtype.val)
      (fun s => P (K.inclusion hK s)) (h.cutLevel hK) := by
  letI := C.charts
  letI := C.manifold
  have hi (s) : ContMDiff S R ∞ (h.cutLevel hK s) := C.corestrict le_rfl (h.smooth _)
  refine ⟨by simp,h.spatial,C.lorentzian h.metric,h.clock.comp (C.smooth.of_le (by simp)),
    fun p => ?_,fun p => p.property,fun p => ?_,fun s => ?_,fun s => ?_,hi,fun s x => ?_⟩
  · rw [C.clockSquare h.metric h.clock]
    exact h.timelike _
  · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,C.boundary,K.ends_iff]
    let r : K := ⟨t p.val,p.property⟩
    have he := K.interior_iff r
    rw [K.mem_lowerEnd_iff,K.mem_upperEnd_iff,← not_or] at he
    exact he.symm
  · ext p
    constructor
    · rintro ⟨x,rfl⟩
      exact h.level _ x
    · intro hp
      obtain ⟨x,hx⟩ : p.val ∈ range (j (K.inclusion hK s)) := by rw [h.levels]; exact hp
      exact ⟨x,Subtype.ext hx⟩
  · exact Topology.IsEmbedding.of_comp (hi s).continuous continuous_subtype_val (h.embedding _)
  · refine Function.Injective.of_comp (f := mfderiv R I Subtype.val (h.cutLevel hK s x)) ?_
    rw [← ContinuousLinearMap.coe_comp,← mfderiv_comp x (C.smooth.mdifferentiable (by simp) _)
      ((hi s).mdifferentiable (by simp) x)]
    exact h.immersion _ x

end Curvature.Coarea.TemporalSlab
