import Curvature.Geometry.NormalProduct.ClockChart.Transverse

/-!
# Smooth clock coordinates through either cap

For `st:main:normal-product`, take an open inverse of the map replacing
the first flattening coordinate by the real clock. Its preimage of
allowed clock values lies on the allowed side of the original chart.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {t : M → ℝ} {J : Time.Domain}
    {p : M} {g : BilinearField I M}

namespace FlatChart
variable (c : FlatChart I J t p)

theorem clock_neighbourhood (ht : SmoothScalar I t) (h : clockSquare I g t p < 0)
    (hj : ∀ q, t q ∈ J.carrier) :
    ∃ (F : Model → ℝ) (U : Set Model), IsOpen U ∧ c.e p ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
      fderiv ℝ F (c.e p) (1,0) ≠ 0 ∧
      (∀ y ∈ c.e.target, y ∈ U → F y = t (c.e.symm y)) ∧
      ∀ y ∈ U, F y ∈ J.carrier → y ∈ c.e.target := by
  obtain ⟨F,V,ho,hm,hw,hf,he⟩ := c.clock_extension ht
  have hn := c.transverse ho hm hw hf he h
  by_cases hb : t p ∈ J.ends
  · have hs : ∃ ε : ℝ, ε * ε = 1 ∧ ∀ r ∈ J.carrier, 0 ≤ ε * (r - t p) := by
      rcases (J.ends_iff _).mp hb with hl|hu
      · exact ⟨1,one_mul _,fun _ hr => by rw [one_mul]; exact sub_nonneg.mpr (hl.2 hr)⟩
      · exact ⟨-1,by norm_num,fun _ hr => by rw [neg_one_mul,neg_sub]; exact sub_nonneg.mpr (hu.2 hr)⟩
    obtain ⟨ε,hε,hs⟩ := hs
    obtain ⟨U,hu,hp,hV,hs'⟩ := c.clock_sign ho hm hw hf he hn hε hs hj
    refine ⟨F,U,hu,hp,hf.mono hV,hn,fun _ hy hy' => he _ hy (hV hy'),fun y hy hf' => ?_⟩
    rw [c.target]
    exact ⟨hw (hV hy),fun _ => (hs' _ hy).mp (hs _ hf')⟩
  · exact ⟨F,V,ho,hm,hf,hn,he,fun _ hy _ => by
      rw [c.target]; exact ⟨hw hy,fun h' => (hb h').elim⟩⟩

/-- Composition with the smooth ambient change, using both directions
of the extension property of the flattening chart. -/
theorem reparameterize (f : OpenPartialHomeomorph Model Model)
    (hp : c.e p ∈ f.source) (hf : ContDiffOn ℝ ∞ f f.source)
    (hi : ContDiffOn ℝ ∞ f.symm f.target) (ht : ∀ q, t q ∈ J.carrier)
    (he : ∀ y ∈ c.e.target, y ∈ f.source → (f y).1 = t (c.e.symm y))
    (hs : ∀ y ∈ f.source, (f y).1 ∈ J.carrier → y ∈ c.e.target) :
    Nonempty (ClockChart I J t p) := by
  let e := c.e.trans f.toPartialEquiv
  have hm : p ∈ e.source := ⟨c.mem,hp⟩
  have ho : IsOpen e.source := c.continuous.isOpen_inter_preimage c.open_source f.open_source
  have ht' : e.target = f.target ∩ (J.carrier ×ˢ (univ : Set X)) := by
    ext y
    change y ∈ f.target ∧ f.symm y ∈ c.e.target ↔ y ∈ f.target ∧ y.1 ∈ J.carrier ∧ y.2 ∈ univ
    constructor
    · rintro ⟨hy,hc⟩
      have hy' := he _ hc (f.map_target hy)
      rw [f.right_inv hy] at hy'
      exact ⟨hy,hy'.symm ▸ ht _,mem_univ _⟩
    · rintro ⟨hy,h₁,_⟩
      exact ⟨hy,hs _ (f.map_target hy) (by rwa [f.right_inv hy])⟩
  refine ⟨⟨e,hm,ho,hf.continuousOn.comp (c.continuous.mono inter_subset_left) inter_subset_right,
    c.continuous_inv.comp (hi.continuousOn.mono inter_subset_left) inter_subset_right,
    f.target,f.open_target,ht',?_,?_,?_⟩⟩
  · intro q hq
    exact (he _ (c.e.map_source hq.1) hq.2).trans (congrArg t (c.e.left_inv hq.1))
  · intro q hq a ha
    obtain ⟨φ,V,hV,hm,hφ,h₁⟩ := c.forward q hq.1 a ha
    refine ⟨f ∘ φ,V ∩ φ ⁻¹' f.source,hφ.continuousOn.isOpen_inter_preimage hV f.open_source,
      ⟨hm,?_⟩,hf.comp (hφ.mono inter_subset_left) inter_subset_right,?_⟩
    · rw [mem_preimage,(h₁ q ha hm).2]
      exact hq.2
    · intro z hz hU
      obtain ⟨hu,hz'⟩ := h₁ z hz hU.1
      refine ⟨⟨hu,show c.e z ∈ f.source by rw [← hz']; exact hU.2⟩,?_⟩
      exact congrArg f hz'
  · intro q hq a ha
    obtain ⟨φ,V,hV,hm,hφ,h₁⟩ := c.inverse q hq.1 a ha
    refine ⟨φ ∘ f.symm,f.target ∩ f.symm ⁻¹' V,
      hi.continuousOn.isOpen_inter_preimage f.open_target hV,⟨f.map_source hq.2,?_⟩,
      hφ.comp (hi.mono inter_subset_left) inter_subset_right,fun y hy hU => ?_⟩
    · change f.symm (f (c.e q)) ∈ V
      rwa [f.left_inv (show c.e q ∈ f.source from hq.2)]
    · exact h₁ _ hy.2 hU.2

include c in
theorem clockChart (ht : SmoothScalar I t) (h : clockSquare I g t p < 0)
    (hj : ∀ q, t q ∈ J.carrier) : Nonempty (ClockChart I J t p) := by
  obtain ⟨F,U,ho,hm,hf,hn,he,hs⟩ := c.clock_neighbourhood ht h hj
  obtain ⟨f,_,hF,hp,hU,hf,hi,_⟩ := Time.time_coordinate ho hm hf hn
  apply c.reparameterize f hp hf hi hj
  · intro y hy hy'
    rw [hF]
    exact he _ hy (hU hy')
  · intro y hy
    rw [hF]
    exact hs _ (hU hy)

end FlatChart

theorem Space.clockChart [FiniteDimensional ℝ E]
    [∀ s : J, ChartedSpace X (Leaf J t s)] (h : Space I g J t) (ht : SmoothScalar I t)
    (p : M) : Nonempty (ClockChart I J t p) := by
  obtain ⟨c⟩ := h.chart p
  exact c.clockChart ht (h.slab.timelike p) h.slab.values

end Curvature.Temporal
