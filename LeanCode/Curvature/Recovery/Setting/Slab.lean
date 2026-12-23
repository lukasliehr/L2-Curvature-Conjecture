import Curvature.Connection.Entries
import Curvature.Connection.Setting.Slab
import Curvature.Geometry.MaximalSlab.Space
import Curvature.Geometry.NormalProduct.ClockChart.Construction
import Curvature.Measure.Coarea.NullSetting.Smooth
import Curvature.Measure.Coarea.Temporal

/-!
# The framed slab

Item (1) of `st:remainder-flux:setting`. A maximal vacuum foliation with an adapted Coulomb frame
over a nonempty interval `J` of length at most one. The leaves are complete, have no boundary and
are embedded with the tangent space `ker dt`, also at the included caps. A long interval is the
image of the clock, and there are local product charts over the clock with images relatively open
in `J × ℝ³`. These charts show that the boundary of the slab consists of the included caps, so the
slab has the leaf and spacetime measures of `Coarea.TemporalSlab`. A clock with timelike gradient
is not constant, so for a single time the leaf lies in a larger manifold and only the leaf is used.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Level Setting)
open Harmonic (X)
open Temporal (ClockChart Leaf Model inclusion)

/-! ### Intervals -/

/-- The interval has two different times. -/
def Long (J : Time.Interval) : Prop := ∃ a ∈ J.carrier, ∃ b ∈ J.carrier, a < b

/-- A long interval as a time domain. -/
abbrev Long.domain {J : Time.Interval} (h : Long J) : Time.Domain := ⟨J,h⟩

theorem subsingleton_of_not_long {J : Time.Interval} (h : ¬Long J) : Subsingleton J := by
  refine ⟨fun a b => Subtype.ext ?_⟩
  rcases lt_trichotomy a.val b.val with hab | hab | hab
  · exact (h ⟨a,a.property,b,b.property,hab⟩).elim
  · exact hab
  · exact (h ⟨b,b.property,a,a.property,hab⟩).elim

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

/-! ### Product charts and the boundary -/

omit [IsManifold I ∞ M] in
/-- A point with a product chart over an interior time is an interior point. -/
theorem interior_of_chart {J : Time.Domain} {p : M} (c : ClockChart I J t p)
    (hdim : finrank ℝ E = 4) (hp : t p ∈ interior J.carrier) : I.IsInteriorPoint p := by
  have := FiniteDimensional.complete ℝ E
  have hs := mem_extChartAt_source (I := I) p
  obtain ⟨f,U,hU,hpU,hf,he⟩ := c.inverse p c.mem p hs
  obtain ⟨k,V,hV,hpV,hk,hkV⟩ := c.forward p c.mem p hs
  let O : Set Model := (c.W ∩ (interior J.carrier ×ˢ univ)) ∩ U
  have hO : O ∈ 𝓝 (c.e p) := ((c.isOpen.inter (isOpen_interior.prod isOpen_univ)).inter hU).mem_nhds
    ⟨⟨c.mem_W c.mem,by rwa [c.time p c.mem],mem_univ _⟩,hpU⟩
  have ht : ∀ y ∈ O, y ∈ c.e.target := fun y hy => by
    rw [c.target]
    exact ⟨hy.1.1,interior_subset hy.1.2.1,mem_univ _⟩
  have hfp : f (c.e p) = extChartAt I p p := by
    rw [(he _ (c.e.map_source c.mem) hpU).2,c.e.left_inv c.mem]
  have hid : k ∘ f =ᶠ[𝓝 (c.e p)] id := by
    have hc := (hf.continuousOn.continuousAt (hU.mem_nhds hpU)).preimage_mem_nhds
      (hfp ▸ hV.mem_nhds hpV)
    filter_upwards [hO,hc] with y hy hyV
    obtain ⟨h₁,h₂⟩ := he y (ht y hy) hy.2
    have h₃ := (hkV _ h₁ (h₂ ▸ hyV)).2
    rw [Function.comp_apply,h₂,h₃,c.e.right_inv (ht y hy)]
    rfl
  have hdf := (hf.contDiffAt (hU.mem_nhds hpU)).hasStrictFDerivAt (by simp)
  have hdk : DifferentiableAt ℝ k (f (c.e p)) :=
    (hk.contDiffAt (hfp ▸ hV.mem_nhds hpV)).differentiableAt (by simp)
  have hl : (fderiv ℝ k (f (c.e p))).comp (fderiv ℝ f (c.e p)) =
      ContinuousLinearMap.id ℝ Model := by
    rw [← fderiv_comp _ hdk hdf.differentiableAt,hid.fderiv_eq,fderiv_id]
  have hi : Function.Injective (fderiv ℝ f (c.e p)) :=
    Function.LeftInverse.injective (g := fderiv ℝ k (f (c.e p))) fun v => DFunLike.congr_fun hl v
  have hd : finrank ℝ Model = finrank ℝ E := by simp [hdim,Model,X,finrank_prod]
  have hr : Function.Surjective (fderiv ℝ f (c.e p)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ f (c.e p)).toLinearMap) hd).mp hi
  have hm := hdf.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hr)
  refine mem_interior_iff_mem_nhds.mpr ?_
  rw [← hfp,← hm]
  refine mem_map.mpr ?_
  filter_upwards [hO] with y hy
  obtain ⟨h₁,h₂⟩ := he y (ht y hy) hy.2
  rw [mem_preimage,h₂]
  exact extChartAt_target_subset_range p ((extChartAt I p).map_source h₁)

/-- The time of an interior point is interior to every interval that contains the clock. -/
theorem time_interior {J : Set ℝ} (hdim : finrank ℝ E = 4) (hg : SmoothMetric I g)
    (ht : SmoothScalar I t) (hv : ∀ p, t p ∈ J) {p : M} (hc : clockSquare I g t p < 0)
    (hp : I.IsInteriorPoint p) : t p ∈ interior J := by
  have hs : Function.Surjective (mvfderiv I t p) := fun r => ⟨r • normalVelocity I g t p,by
    rw [map_smul,hg.normalVelocity_clock hc,smul_eq_mul,mul_one]⟩
  let D : E ≃L[ℝ] ℝ × X := ContinuousLinearEquiv.ofFinrankEq (by simp [hdim,X,finrank_prod])
  obtain ⟨Y,hY⟩ := Coarea.temporal_chart D hp ((Coarea.scalar_contMDiff ht).of_le (by simp)) hs
  have ho : IsOpenMap fun y : E => (D y).1 := isOpenMap_fst.comp D.toHomeomorph.isOpenMap
  refine mem_interior.mpr ⟨(fun y => (D y).1) '' Y.source,?_,ho _ Y.source_open,
    Y.invFun p,Y.map_target hY,Y.inv_time hY⟩
  rintro _ ⟨y,hy,rfl⟩
  change (D y).1 ∈ J
  rw [← Y.time y hy]
  exact hv _

/-! ### The structure -/

/-- Item (1) of `st:remainder-flux:setting`. The setting `C` contains the maximal foliation, its
lapse and an adapted frame. The leaf at the time `s` is the image of `j s`. -/
structure FramedSlab (C : Setting I g t) (J : Time.Interval) (P : J → Type*)
    [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
    [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] (j : ∀ s, P s → M) : Prop where
  vacuum : C.metric.Vacuum
  coulomb : C.Coulomb
  nonempty : J.carrier.Nonempty
  length : volume J.carrier ≤ 1
  level : ∀ s, Level I 𝓘(ℝ,X) t s.val (j s)
  occupied : ∀ s, Nonempty (P s)
  complete : ∀ s, (C.spatial (level s)).LengthComplete
  image : Long J → range t = J.carrier
  charts : ∀ (h : Long J) (p : M), Nonempty (ClockChart I h.domain t p)

namespace FramedSlab

variable {C : Setting I g t} {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] {j : ∀ s, P s → M} (h : FramedSlab C J P j)

include h

theorem values (hJ : Long J) (p : M) : t p ∈ J.carrier := h.image hJ ▸ mem_range_self p

/-- The boundary of the slab consists of the points over the included caps. -/
theorem interior_iff (hJ : Long J) (p : M) :
    I.IsInteriorPoint p ↔ t p ∈ interior J.carrier :=
  ⟨time_interior C.dim C.metric.toSmoothMetric C.clock (h.values hJ) (C.timelike p),
    fun hp => interior_of_chart (h.charts hJ p).some C.dim hp⟩

/-- A slab over a long interval has the leaf and spacetime measures of the coarea formula. -/
theorem temporal (hJ : Long J) : Coarea.TemporalSlab (V := X) I g hJ.domain t P j where
  dimension := C.dim
  spatial := by simp [X]
  metric := C.metric
  clock := (Coarea.scalar_contMDiff C.clock).of_le (by simp)
  timelike := C.timelike
  values := h.values hJ
  interior := h.interior_iff hJ
  levels s := (h.level s).full
  embedding s := (h.level s).embedding
  smooth s := (h.level s).smooth
  immersion s := (h.level s).injective

/-- The leaves are the level sets of the clock and their tangent space is `ker dt`. -/
theorem level_tangent (s : J) : range (j s) = {p | t p = s.val} ∧ ∀ x : P s,
    LinearMap.range (mfderiv 𝓘(ℝ,X) I (j s) x).toLinearMap =
      LinearMap.ker (mvfderiv I t (j s x)).toLinearMap :=
  ⟨(h.level s).full,(h.level s).tangent C.metric.toSmoothMetric C.clock C.timelike C.dim⟩

omit h in
/-- The signs of the boost entries, and `a = ∇ log n`. -/
theorem boost_signs (C : Setting I g t) (p : M) (i j : Fin 3) :
    C.a i p = C.A 0 p 0 i.succ ∧ C.k i j p = -C.A i.succ p 0 j.succ ∧
      C.a i p = C.d (fun q => Real.log (lapse I g t q)) p i :=
  ⟨(C.boost_entries p i j).2.2.1.symm,by rw [(C.boost_entries p i j).1,neg_neg],
    C.acceleration_log i p⟩

end FramedSlab

/-- A maximal slab of length at most one with an adapted Coulomb frame is a framed slab. -/
theorem FramedSlab.of_maximalSlab {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
    {g : BilinearField (𝓡∂ 4) M} {J : Time.Domain} {t : M → ℝ} {a b : ℝ}
    {o : DivCurl.TimeOrientation (𝓡∂ 4) g} [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] (h : MaximalSlab g J t a b o)
    (hab : b - a ≤ 1) (frame : ∀ p : M, Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) p))
    (orthonormal : ∀ p, Observer.LorentzFrame (g p).toBilinForm (frame p) 0)
    (first : ∀ p, frame p 0 = normal (𝓡∂ 4) g t p)
    (smooth : ∀ i, SmoothField (𝓡∂ 4) (fun p => frame p i))
    (hc : (h.toSetting frame orthonormal first smooth).Coulomb) :
    FramedSlab (h.toSetting frame orthonormal first smooth) J.toInterval (Leaf J t)
      (inclusion J t) where
  vacuum := h.vacuum
  coulomb := hc
  nonempty := J.proper.imp fun _ h => h.1
  length := by
    rw [h.interval,Real.volume_Icc]
    exact ENNReal.ofReal_le_one.mpr hab
  level := h.connection_level
  occupied s := by
    obtain ⟨p,hp⟩ : s.val ∈ range t := by
      rw [h.onto]
      exact s.property
    exact ⟨⟨p,hp⟩⟩
  complete s := (h.level s).complete
  image _ := h.onto
  charts _ p := h.space.clockChart h.clock p

end Curvature.Recovery
