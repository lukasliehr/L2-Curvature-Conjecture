import Curvature.Einstein.Cap.Collar.Endpoint
import Curvature.Geometry.NormalProduct.Assembly.Product

/-!
# Smooth products with leaf and clock coordinates

The product used for a collar in `st:einstein-b:cap-matching:same-side`
need not be normal. Only the homeomorphism, level law, boundary
description and smooth coordinate representatives are used.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Einstein.Cap

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)
variable {N M Q : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M]
    [TopologicalSpace Q] [ChartedSpace Space Q] {ε : ℝ} {A : Face N M ε}
    {J : Time.Domain} {t : M → ℝ} {Y : ℝ × Q → M} {c : J}

/-- A smooth clock product, allowing included as well as missing ends. -/
structure ClockProduct (J : Time.Domain) (t : M → ℝ) (Y : ℝ × Q → M) : Prop where
  embedding : Topology.IsEmbedding (fun z : J × Q => Y (z.1,z.2))
  onto : Function.Surjective (fun z : J × Q => Y (z.1,z.2))
  level : ∀ s ∈ J.carrier, ∀ x, t (Y (s,x)) = s
  boundary : ∀ p : M, (R).IsBoundaryPoint p ↔ t p ∈ J.ends
  chart : ∀ χ ∈ maximalAtlas S ∞ Q, ∀ s ∈ J.carrier, ∀ x ∈ χ.source,
    ∀ a, Y (s,x) ∈ (extChartAt R a).source →
      ∃ D : Temporal.LabelRep R J Y χ a, (s,χ x) ∈ D.D
  inverse : Temporal.SmoothInverse R t (fun p => ((embedding.toHomeomorphOfSurjective onto).symm p).2)

namespace ClockProduct

variable (P : ClockProduct J t Y)

def homeo : J × Q ≃ₜ M := P.embedding.toHomeomorphOfSurjective P.onto

def label (p : M) : Q := (P.homeo.symm p).2

def patch (A : Face N M ε) : N → Q := P.label ∘ A.j

def collarMap (A : Face N M ε) (c : J) (z : ℝ × N) : M :=
  Y (c.val+z.1,P.patch A z.2)

omit [IsManifold R ∞ M] in
theorem label_map {s : ℝ} (hs : s ∈ J.carrier) (x : Q) : P.label (Y (s,x)) = x :=
  congrArg Prod.snd (P.homeo.symm_apply_apply (⟨s,hs⟩,x))

omit [IsManifold R ∞ M] in
theorem map_label {p : M} (hs : t p = c.val) : Y (c.val,P.label p) = p := by
  obtain ⟨⟨s,x⟩,rfl⟩ := P.onto p
  have he : c.val = s.val := hs.symm.trans (P.level _ s.property x)
  rw [P.label_map s.property,he]

theorem patch_left (hc : ∀ q, t (A.j q) = c.val) (q : N) :
    Y (c.val,P.patch A q) = A.j q := P.map_label (hc q)

theorem patch_injective (hc : ∀ q, t (A.j q) = c.val) : Function.Injective (P.patch A) := by
  intro x y he
  apply A.embedding.injective
  rw [← P.patch_left hc x,← P.patch_left hc y,he]

omit [IsManifold R ∞ M] in
theorem of_normal {g : BilinearField R M}
    (p : Temporal.Parametrization R g J t Y) (h : NormalLapse.Product (V := Space) R g J t Y)
    (hi : Temporal.SmoothInverse R t p.label)
    (hb : ∀ x : M, (R).IsBoundaryPoint x ↔ t x ∈ J.ends) : ClockProduct J t Y := by
  refine ⟨p.embedding,p.onto,p.level,hb,?_,hi⟩
  intro χ hχ s hs x hx a ha
  obtain ⟨D,hd⟩ := h.chart χ hχ s hs x hx a ha
  exact ⟨⟨D.D,D.f,D.isOpen,D.smooth,D.maps,D.agrees⟩,hd⟩

omit [IsManifold R ∞ M] in
theorem of_conclusion {g : BilinearField R M}
    [∀ s : J, ChartedSpace Space (Temporal.Leaf J t s)] {s₀ : J} {ι : Q → M}
    (h : Temporal.Space R g J t) (p : Temporal.ProductConclusion R g J t s₀ ι Y) :
    ClockProduct J t Y :=
  of_normal p.1 p.2.1 (p.2.2.2.1 p.1).1 h.boundary

variable [IsManifold S ∞ Q]

omit [IsManifold R ∞ M] in
theorem label_smooth : ContMDiff R S ∞ P.label := by
  intro p
  let χ := chartAt Space (P.label p)
  have hc := chart_mem_maximalAtlas (I := S) (n := ∞) (P.label p)
  obtain ⟨f,U,ho,hm,hf,he⟩ := P.inverse χ hc p (mem_chart_source _ _) p
    (mem_extChartAt_source _)
  rw [contMDiffAt_iff_target]
  refine ⟨(continuous_snd.comp P.homeo.symm.continuous).continuousAt,?_⟩
  have hf' : ContMDiffAt 𝓘(ℝ,X) S ∞ (fun z => (f z).2) (extChartAt R p p) :=
    (hf.snd.contDiffAt (ho.mem_nhds hm)).contMDiffAt
  have hp : ContMDiffAt R 𝓘(ℝ,X) ∞ (extChartAt R p) p := contMDiffAt_extChartAt
  apply (hf'.comp p hp).congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source (I := R) p),
    hp.continuousAt.preimage_mem_nhds (ho.mem_nhds hm)] with q hq hu
  exact (congrArg Prod.snd (he q hq hu).2).symm

include P in
theorem slice_smooth (c : J) : ContMDiff S R ∞ (fun x => Y (c.val,x)) := by
  intro x
  let χ := chartAt Space x
  let a := Y (c.val,x)
  have hc := chart_mem_maximalAtlas (I := S) (n := ∞) x
  have hx : x ∈ χ.source := mem_chart_source _ _
  obtain ⟨D,hd⟩ := P.chart χ hc _ c.property x hx a (mem_extChartAt_source _)
  rw [contMDiffAt_iff_of_mem_source (mem_chart_source Space x) (mem_chart_source Half a)]
  refine ⟨(P.embedding.continuous.comp
    ((continuous_const (y := c)).prodMk continuous_id)).continuousAt,
      ContDiffAt.contDiffWithinAt ?_⟩
  have hf : ContDiffAt ℝ ∞ (fun y => D.f (c.val,y)) (χ x) :=
    (D.smooth.contDiffAt (D.isOpen.mem_nhds hd)).comp (χ x) (contDiffAt_const.prodMk contDiffAt_id)
  apply hf.congr_of_eventuallyEq
  filter_upwards [χ.open_target.mem_nhds (χ.map_source hx),
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (D.isOpen.mem_nhds hd)] with y hy hu
  have hh := D.agrees _ c.property (χ.symm y) (χ.map_target hy) (by rwa [χ.right_inv hy])
  rw [χ.right_inv hy] at hh
  exact hh.symm

theorem patch_smooth (A : Face N M ε) : ContMDiff S S ∞ (P.patch A) :=
  P.label_smooth.comp A.smooth

variable [IsManifold S ∞ N]

theorem patch_local (hc : ∀ q, t (A.j q) = c.val) :
    IsLocalDiffeomorph S S ∞ (P.patch A) := by
  intro x
  have hh := P.patch_smooth A
  have hi : Function.Injective (mfderiv S S (P.patch A) x) := by
    intro u v huv
    have he : (fun y => Y (c.val,y)) ∘ P.patch A = A.j := funext (P.patch_left hc)
    have hD := mfderiv_comp x ((P.slice_smooth c).mdifferentiable (by simp) (P.patch A x))
      (hh.mdifferentiable (by simp) x)
    rw [he] at hD
    apply A.immersion x
    rw [hD]
    exact congrArg (mfderiv S R (fun y => Y (c.val,y)) (P.patch A x)) huv
  letI := tangent_finite S x
  letI := tangent_finite S (P.patch A x)
  exact chart_inverse (by simp) hh ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv S S (P.patch A) x).toLinearMap) (by rw [tangent_finrank,tangent_finrank])).mp hi⟩

theorem patch_open (hc : ∀ q, t (A.j q) = c.val) :
    Topology.IsOpenEmbedding (P.patch A) :=
  .of_continuous_injective_isOpenMap (P.patch_smooth A).continuous (P.patch_injective hc)
    (P.patch_local hc).isOpenMap

end ClockProduct
end Curvature.Einstein.Cap
