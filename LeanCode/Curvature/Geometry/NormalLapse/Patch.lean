import Curvature.Geometry.NormalLapse.Pullback

/-!
# Local zero-shift charts meeting a time face

For `st:a30-smooth-trace:normal-lapse`, shrink the product map and the
ambient representatives to a common open neighbourhood, and obtain an
actual metric pullback on its intersection with the time domain.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.NormalLapse
open NormalFoliation (space time)
open Atlas (differential)

variable {E V H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace V N]

local notation "S" => 𝓘(ℝ,V)

variable [FiniteDimensional ℝ E]

variable {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {X : ℝ × N → M} {χ : OpenPartialHomeomorph N V} {a : M}
    {s : ℝ} {x : N}

variable [IsManifold I ∞ M] [IsManifold 𝓘(ℝ,V) ∞ N]
    (P : Product (V := V) I g J t X)

open Chart
open Atlas (coefficients coefficients_apply)
variable [FiniteDimensional ℝ V]

/-- A single product chart common to the metric, normal and inclusion. -/
structure Patch (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (J : Time.Domain) (t : M → ℝ) (X : ℝ × N → M) (χ : OpenPartialHomeomorph N V) where
  a : M
  R : Rep I J X χ a
  W : Set (ℝ × V)
  sub : W ⊆ R.D
  A : E → Form E
  U : Set E
  Y : E → E
  D : Set E
  n : ℝ × V → ℝ
  h : ℝ × V → Form V
  B : ℝ × V → Form (ℝ × V)
  block : NormalFoliation.Block W n h B
  pull : MetricPullbackOn R.f B A ((J.carrier ×ˢ χ.target) ∩ W) W U
  metric : ∀ s ∈ J.carrier, ∀ x ∈ χ.source, (s,χ x) ∈ W →
    MetricRepresentative I g a (X (s,x)) A U
  field : ∀ s ∈ J.carrier, ∀ x ∈ χ.source, (s,χ x) ∈ W →
    VectorRepresentative I (normal I g t) a (X (s,x)) Y D
  lapse : ∀ s ∈ J.carrier, ∀ x ∈ χ.source, (s,χ x) ∈ W → n (s,χ x) = Product.n I g t X s x
  spatial : ∀ s ∈ J.carrier, ∀ x ∈ χ.source, (s,χ x) ∈ W →
    h (s,χ x) = coefficients χ (Product.G I g X s) (χ x)

include P in
theorem Product.patch (hχ : χ ∈ maximalAtlas S ∞ N)
    (hs : s ∈ J.carrier) (hx : x ∈ χ.source) :
    ∃ C : Patch I g J t X χ, (s,χ x) ∈ C.W := by
  let a := X (s,x)
  have ha := mem_extChartAt_source (I := I) a
  obtain ⟨R,hr⟩ := P.chart χ hχ s hs x hx a ha
  obtain ⟨A,U,hA⟩ := P.metric.toSmoothMetric.local_extension a a ha
  obtain ⟨Y,D,hY⟩ := P.metric.toSmoothMetric.smooth_normal P.clock P.timelike a a ha
  let O := R.D ∩ R.f ⁻¹' (U ∩ D)
  have ho : IsOpen O := R.smooth.continuousOn.isOpen_inter_preimage R.isOpen
    (hA.metric.isOpen.inter hY.isOpen)
  have hm : (s,χ x) ∈ O := by
    refine ⟨hr,?_⟩
    rw [mem_preimage,R.agrees s hs x hx hr]
    exact ⟨hA.mem,hY.mem⟩
  have hc : ContDiffOn ℝ ∞ (R.raw A) O :=
    (R.raw_smooth hA.metric).mono fun _ hz => ⟨hz.1,hz.2.1⟩
  have hsym (z) (hz : z ∈ O) (u v) : R.raw A z u v = R.raw A z v u :=
    hA.metric.symm (R.f z) hz.2.1 _ _
  obtain ⟨ht,hv,_⟩ := R.raw_blocks P hχ hA hs hx hr hm.2.1
  have ht' : timeBlock (R.raw A (s,χ x)) < 0 := by
    rw [ht]
    exact neg_neg_of_pos (sq_pos_of_pos (lapse_pos (P.timelike _)))
  have hp (v) (hn : v ≠ 0) : 0 < spatialBlock (R.raw A (s,χ x)) v v := by
    rw [hv,coefficients_apply hχ hx]
    exact (P.slice_metric hs).positive x _
      ((map_ne_zero_iff _ (differential hχ hx).symm.injective).mpr hn)
  obtain ⟨W,hw,hm',hb⟩ := extend_block ho hm hc hsym ht' hp
  have hs' : W ⊆ R.D := hw.trans inter_subset_left
  have hf (r) (hu : r ∈ J.carrier) (y) (hy : y ∈ χ.source) (hz : (r,χ y) ∈ W) :
      extChartAt I a (X (r,y)) ∈ U ∩ D := by
    rw [← R.agrees r hu y hy (hs' hz)]
    exact (hw hz).2
  refine ⟨⟨a,R,W,hs',A,U,Y,D,_,_,_,hb,?_,?_,?_,?_,?_⟩,hm'⟩
  · refine ⟨hb.ambient,hA.metric,R.smooth.mono hs',
      (J.uniqueDiff.prod χ.open_target.uniqueDiffOn).inter hb.isOpen,
      inter_subset_right,fun _ hz => (hw hz.2).2.1,?_,?_⟩
    · rw [finrank_prod,finrank_self,P.spatial,P.dimension]
    · rintro ⟨r,z⟩ ⟨⟨hu,hz⟩,hm⟩ u v
      obtain ⟨y,hy,rfl⟩ := χ.surjOn hz
      have he := (R.raw_blocks P hχ hA hu hy (hs' hm) (hw hm).2.1).2.2
      rw [he]
      rfl
  · exact fun r hu y hy hz =>
      ⟨R.maps r hu y hy (hs' hz),(hf r hu y hy hz).1,hA.metric,hA.agrees⟩
  · exact fun r hu y hy hz =>
      ⟨hY.isOpen,(hf r hu y hy hz).2,hY.smooth,hY.agrees⟩
  · intro r hu y hy hz
    rw [(R.raw_blocks P hχ hA hu hy (hs' hz) (hw hz).2.1).1,neg_neg]
    exact Real.sqrt_sq (lapse_pos (P.timelike _)).le
  · exact fun r hu y hy hz => (R.raw_blocks P hχ hA hu hy (hs' hz) (hw hz).2.1).2.1

end Curvature.NormalLapse
