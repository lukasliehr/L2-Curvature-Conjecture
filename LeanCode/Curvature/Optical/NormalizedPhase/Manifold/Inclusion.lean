import Curvature.Geometry.Clock
import Curvature.Optical.NormalizedPhase.AngleInverse
import Curvature.WaveAtlas.IntervalProduct

/-!
# The product manifold of an interval and ℝ³

For Lemma `st:fd119-1:slab`. On `J × ℝ³` use the product atlas with the inward affine time
coordinate at an included endpoint. The inclusion ι in `ℝ × ℝ³` is affine in these charts, so its
differential is an isomorphism at every point and functions with local open extensions on the
slab are smooth scalars on the manifold.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.NormalizedPhase.Interval

open Angular (Space)
open NormalData (Event)
open Slab (side)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- The model of the product, with the inward time coordinate first. -/
abbrev model := Time.halfModel.prod 𝓘(ℝ,Space)

local notation "A" => model
local notation "𝓔" => 𝓘(ℝ,Event)

variable {J : Time.Domain}

/-- The inclusion of the product in `ℝ × ℝ³`. -/
def incl (q : J × Space) : Event := (q.1.val,q.2)

theorem incl_mem (q : J × Space) : incl q ∈ side J.carrier Space := ⟨q.1.property,mem_univ _⟩

theorem incl_injective : Function.Injective (incl : J × Space → Event) := by
  rintro ⟨s,x⟩ ⟨r,y⟩ h
  obtain ⟨h1,h2⟩ := Prod.mk.inj (show (s.val,x) = (r.val,y) from h)
  exact Prod.ext (Subtype.ext h1) h2

theorem incl_continuous : Continuous (incl : J × Space → Event) :=
  (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd

theorem incl_embedding : Topology.IsEmbedding (incl : J × Space → Event) :=
  Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id

/-- The coordinates of the product chart centred at a. -/
def fwd (a : J × Space) (z : Event) : Event := ((J.preferred a.1).into z.1,z.2)

/-- The inverse coordinates of the product chart centred at a. -/
def bwd (a : J × Space) (z : Event) : Event := ((J.preferred a.1).out z.1,z.2)

theorem fwd_smooth (a : J × Space) : ContDiff ℝ ∞ (fwd a) :=
  ((J.preferred a.1).into_smooth.comp contDiff_fst).prodMk contDiff_snd

theorem bwd_smooth (a : J × Space) : ContDiff ℝ ∞ (bwd a) :=
  ((J.preferred a.1).out_smooth.comp contDiff_fst).prodMk contDiff_snd

theorem fwd_bwd (a : J × Space) (z : Event) : fwd a (bwd a z) = z :=
  Prod.ext ((J.preferred a.1).into_out z.1) rfl

theorem bwd_fwd (a : J × Space) (z : Event) : bwd a (fwd a z) = z :=
  Prod.ext ((J.preferred a.1).out_into z.1) rfl

theorem bwd_invertible (a : J × Space) (z : Event) : (fderiv ℝ (bwd a) z).IsInvertible :=
  fderiv_invertible ((bwd_smooth a).differentiable (by simp))
    ((fwd_smooth a).differentiable (by simp)) (fwd_bwd a) (bwd_fwd a) z

theorem mem_source {a q : J × Space} :
    q ∈ (extChartAt A a).source ↔ q.1 ∈ (J.preferred a.1).source := by
  rw [extChartAt_source]
  change q ∈ (J.preferred a.1).source ×ˢ (univ : Set Space) ↔ _
  exact ⟨fun h => h.1,fun h => ⟨h,mem_univ _⟩⟩

theorem chart_apply {a q : J × Space} (hq : q ∈ (extChartAt A a).source) :
    extChartAt A a q = fwd a (incl q) :=
  Prod.ext ((J.preferred a.1).half_forward (mem_source.mp hq)) rfl

theorem bwd_chart {a q : J × Space} (hq : q ∈ (extChartAt A a).source) :
    bwd a (extChartAt A a q) = incl q := by rw [chart_apply hq,bwd_fwd]

theorem incl_symm {a : J × Space} {y : Event} (hy : y ∈ (extChartAt A a).target) :
    incl ((extChartAt A a).symm y) = bwd a y := by
  rw [← bwd_chart ((extChartAt A a).map_target hy),(extChartAt A a).right_inv hy]

theorem incl_eventually {a q : J × Space} (hq : q ∈ (extChartAt A a).source) :
    bwd a ∘ extChartAt A a =ᶠ[𝓝 q] incl := by
  filter_upwards [extChartAt_source_mem_nhds' hq] with z hz using bwd_chart hz

theorem incl_smooth : ContMDiff A 𝓔 ∞ (incl : J × Space → Event) := fun q =>
  ((bwd_smooth q).contMDiff.contMDiffAt.comp q contMDiffAt_extChartAt).congr_of_eventuallyEq
    (incl_eventually (mem_extChartAt_source q)).symm

/-- The differential of the inclusion. -/
def dι (q : J × Space) : TangentSpace A q →L[ℝ] Event := mfderiv A 𝓔 incl q

theorem incl_deriv {a q : J × Space} (hq : q ∈ (extChartAt A a).source) :
    dι q = (fderiv ℝ (bwd a) (extChartAt A a q)).comp (chartD A a q) := by
  have ha : MDifferentiableAt A 𝓔 (extChartAt A a) q :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source A])
  have hb : MDifferentiableAt 𝓔 𝓔 (bwd a) (extChartAt A a q) :=
    ((bwd_smooth a).differentiable (by simp) _).mdifferentiableAt
  have h := mfderiv_comp q hb ha
  rw [mfderiv_eq_fderiv] at h
  exact ((incl_eventually hq).mfderiv_eq (I := A) (I' := 𝓔)).symm.trans h

theorem incl_invertible (q : J × Space) : (dι q).IsInvertible := by
  rw [incl_deriv (mem_extChartAt_source q)]
  exact (bwd_invertible q _).comp (chartD_invertible A (mem_extChartAt_source q))

theorem incl_mdifferentiable (q : J × Space) : HasMFDerivAt A 𝓔 incl q (dι q) :=
  (incl_smooth.mdifferentiable (by simp) q).hasMFDerivAt

section Target
variable {B K L : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace K]
    {S : ModelWithCorners ℝ B K} [TopologicalSpace L] [ChartedSpace K L] {f : L → J × Space}
    {D : Set L} {x : L}

/-- A map into the product is smooth when its two components are smooth. -/
theorem smooth_into (hf : ContMDiffWithinAt S 𝓔 ∞ (incl ∘ f) D x) :
    ContMDiffWithinAt S A ∞ f D x := by
  have hc : ContinuousWithinAt f D x :=
    incl_embedding.continuousWithinAt_iff.mpr hf.continuousWithinAt
  refine contMDiffWithinAt_iff_target.mpr ⟨hc,?_⟩
  have hs := hc.eventually ((isOpen_extChartAt_source (I := A) (f x)).mem_nhds
    (mem_extChartAt_source (f x)))
  refine (((fwd_smooth (f x)).contMDiff.contMDiffAt.comp_contMDiffWithinAt x hf)
    ).congr_of_eventuallyEq (hs.mono fun y hy => chart_apply hy)
    (chart_apply (mem_extChartAt_source (f x)))

/-- A map with local open extensions into `ℝ × ℝ³` has them in the charts of the product. -/
theorem chart_extension {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {D : Set B} {x : B}
    {f : B → J × Space} (hx : x ∈ D) (hf : Coarea.ExtendsAt ∞ D x (incl ∘ f)) {b : J × Space}
    (hb : f x ∈ (extChartAt A b).source) : Coarea.ExtendsAt ∞ D x (extChartAt A b ∘ f) := by
  obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp (J.preferred b.1).open_source
  have hs (z : J × Space) : z ∈ (extChartAt A b).source ↔ (incl z).1 ∈ V := by
    rw [mem_source,← he]
    rfl
  obtain ⟨k,W,ho,hw,hk,hh⟩ := hf
  have hv (y : B) (hy : y ∈ D ∩ W) : k y ∈ Prod.fst ⁻¹' V ↔ f y ∈ (extChartAt A b).source := by
    rw [hh hy,hs]
    rfl
  refine ⟨fwd b ∘ k,W ∩ k ⁻¹' (Prod.fst ⁻¹' V),
    hk.continuousOn.isOpen_inter_preimage ho (hV.preimage continuous_fst),
    ⟨hw,(hv x ⟨hx,hw⟩).mpr hb⟩,(fwd_smooth b).comp_contDiffOn (hk.mono inter_subset_left),
    fun y hy => ?_⟩
  change fwd b (k y) = extChartAt A b (f y)
  rw [chart_apply ((hv y ⟨hy.1,hy.2.1⟩).mp hy.2.2),hh ⟨hy.1,hy.2.1⟩]
  rfl

end Target

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : Event → W}

/-- The chain rule for functions on the slab. -/
theorem has_deriv {q : J × Space}
    (hF : DifferentiableWithinAt ℝ F (side J.carrier Space) (incl q)) :
    HasMFDerivAt A 𝓘(ℝ,W) (F ∘ incl) q
      ((fderivWithin ℝ F (side J.carrier Space) (incl q)).comp (dι q)) :=
  hasMFDerivWithinAt_univ.mp (hF.hasFDerivWithinAt.hasMFDerivWithinAt.comp q
    (incl_mdifferentiable q).hasMFDerivWithinAt fun z _ => incl_mem z)

/-- Local open extensions on the slab give local open extensions in the charts. -/
theorem extension (hF : Slab.Smooth J.carrier F) {a q : J × Space}
    (hq : q ∈ (extChartAt A a).source) :
    ∃ (f : Event → W) (U : Set Event), IsOpen U ∧ bwd a (extChartAt A a q) ∈ U ∧
      ContDiffOn ℝ ∞ f U ∧ EqOn f F (side J.carrier Space ∩ U) := by
  obtain ⟨U,f,ho,hu,hf,he⟩ := (hF (incl q) (incl_mem q)).open_extension
  rw [bwd_chart hq]
  exact ⟨f,U,ho,hu,hf,he⟩

theorem smooth_scalar {F : Event → ℝ} (hF : Slab.Smooth J.carrier F) :
    SmoothScalar A (F ∘ incl : J × Space → ℝ) := by
  intro q a hq
  obtain ⟨f,U,ho,hu,hf,he⟩ := extension hF hq
  refine ⟨f ∘ bwd a,bwd a ⁻¹' U,ho.preimage (bwd_smooth a).continuous,hu,
    hf.comp (bwd_smooth a).contDiffOn fun _ h => h,fun z hz hU => ?_⟩
  change f (bwd a (extChartAt A a z)) = F (incl z)
  rw [mem_preimage,bwd_chart hz] at hU
  rw [bwd_chart hz]
  exact he ⟨incl_mem z,hU⟩

/-- The chart transitions are restrictions of affine maps of `ℝ × ℝ³`. -/
theorem transitions : HasChartExtensions A A (id : J × Space → J × Space) := by
  intro q a b ha hb
  obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp (J.preferred b.1).open_source
  have hs (z : J × Space) : z ∈ (extChartAt A b).source ↔ (incl z).1 ∈ V := by
    rw [mem_source,← he]
    rfl
  have hc : Continuous fun z => (bwd a z).1 := continuous_fst.comp (bwd_smooth a).continuous
  refine ⟨fwd b ∘ bwd a,(fun z => (bwd a z).1) ⁻¹' V,hV.preimage hc,?_,
    ((fwd_smooth b).comp (bwd_smooth a)).contDiffOn,fun z hz hU => ?_,fun z hz hU => ?_⟩
  · rw [mem_preimage,bwd_chart ha]
    exact (hs q).mp hb
  · rw [mem_preimage,bwd_chart hz] at hU
    exact (hs z).mpr hU
  · rw [mem_preimage,bwd_chart hz] at hU
    change fwd b (bwd a (extChartAt A a z)) = extChartAt A b z
    rw [bwd_chart hz,chart_apply ((hs z).mpr hU)]

/-- The slice at time r. -/
def slice (r : J) (x : Space) : J × Space := (r,x)

theorem slice_smooth (r : J) : ContMDiff 𝓘(ℝ,Space) A ∞ (slice r) :=
  contMDiff_const.prodMk contMDiff_id

theorem slice_embedding (r : J) : Topology.IsEmbedding (slice r) :=
  Topology.IsEmbedding.of_comp (continuous_const.prodMk continuous_id) continuous_snd
    Topology.IsEmbedding.id

/-- The slice vectors are the vectors `(0,v)` of `ℝ × ℝ³`. -/
theorem slice_deriv (r : J) (x v : Space) :
    dι (slice r x) (mfderiv 𝓘(ℝ,Space) A (slice r) x v) = ((0:ℝ),v) := by
  have h := mfderiv_comp x (incl_smooth.mdifferentiable (by simp) (slice r x))
    ((slice_smooth r).mdifferentiable (by simp) x)
  have he : incl ∘ slice r = fun x => (r.val,x) := rfl
  rw [he,mfderiv_eq_fderiv,(hasFDerivAt_prodMk_right (𝕜 := ℝ) r.val x).fderiv] at h
  exact (DFunLike.congr_fun h v).symm

end Curvature.Optical.NormalizedPhase.Interval
