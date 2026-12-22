import Curvature.Geometry.NormalLapse
import Curvature.Optical.ReferenceCut.Inclusion

/-!
# The normal product identification of a cut

For Lemma `st:fd119-1:reference-cut`. A manifold N with a diffeomorphism e onto ℝ³ labels the
cut by `(t,y) ↦ (t,e(y))`. In a product chart this map is affine in t and smooth in y with
invertible differential up to both caps, and its velocity `∂_t` is nT.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical

open Angular (Space)
open NormalData (Event)
open NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model
local notation "S" => 𝓘(ℝ,Space)

namespace ReferenceCut

theorem local_inverse_invertible {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) (hx : g (f x) = x)
    (left : ∀ᶠ y in 𝓝 x, g (f y) = y) (right : ∀ᶠ y in 𝓝 (f x), f (g y) = y) :
    (fderiv ℝ f x).IsInvertible := by
  refine .of_inverse (g := fderiv ℝ g (f x)) ?_ ?_
  · have hf' : HasFDerivAt f (fderiv ℝ f x) (g (f x)) := by rw [hx]; exact hf.hasFDerivAt
    exact (hf'.comp (f x) hg.hasFDerivAt).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq right)
  · exact (hg.hasFDerivAt.comp x hf.hasFDerivAt).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq left)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    (e : N ≃ₘ^∞⟮S,S⟯ Space) {K : Time.Domain} (a : K)

open Classical in
/-- The identification `(t,y) ↦ (t,e(y))`, with a fixed value of the clock off the interval. -/
def label (z : ℝ × N) : K × Space := (if h : z.1 ∈ K.carrier then ⟨z.1,h⟩ else a,e z.2)

theorem label_mem {s : ℝ} (hs : s ∈ K.carrier) (y : N) : label e a (s,y) = (⟨s,hs⟩,e y) := by
  rw [label,dif_pos hs]

theorem label_coe (q : K × N) : label e a (q.1,q.2) = (q.1,e q.2) := label_mem e a q.1.property _

theorem label_leaf {s : ℝ} (hs : s ∈ K.carrier) :
    NormalLapse.leaf (label e a) s = slice ⟨s,hs⟩ ∘ e := funext (label_mem e a hs)

theorem leaf_deriv {s : ℝ} (hs : s ∈ K.carrier) (y : N) (v : TangentSpace S y) :
    dι (label e a (s,y)) (mfderiv S A (NormalLapse.leaf (label e a) s) y v) =
      ((0:ℝ),mfderiv S S e y v) := by
  have h := mfderiv_comp_apply y ((slice_smooth ⟨s,hs⟩).mdifferentiable (by simp) (e y))
    (e.mdifferentiable (by simp) y) v
  rw [← label_leaf e a hs] at h
  rw [h]
  have hl := label_mem e a hs y
  change dι (label e a (s,y)) _ = _
  rw [hl]
  exact slice_deriv ⟨s,hs⟩ (e y) _

variable {χ : OpenPartialHomeomorph N Space} (hχ : χ ∈ maximalAtlas S ∞ N)
include hχ

/-- The representation of e in a chart of N. -/
theorem chart_label : ContDiffOn ℝ ∞ (e ∘ χ.symm) χ.target ∧
    ∀ z ∈ χ.target, (fderiv ℝ (e ∘ χ.symm) z).IsInvertible := by
  have hs : ContDiffOn ℝ ∞ (e ∘ χ.symm) χ.target :=
    (e.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hχ)).contDiffOn
  refine ⟨hs,fun z hz => ?_⟩
  have ho : IsOpen (e.symm ⁻¹' χ.source) := χ.open_source.preimage e.symm.continuous
  have hi : ContDiffOn ℝ ∞ (χ ∘ e.symm) (e.symm ⁻¹' χ.source) :=
    ((contMDiffOn_of_mem_maximalAtlas hχ).comp e.symm.contMDiff.contMDiffOn
      fun _ h => h).contDiffOn
  have hm : e (χ.symm z) ∈ e.symm ⁻¹' χ.source := by
    rw [mem_preimage,e.symm_apply_apply]
    exact χ.map_target hz
  have hl {y : Space} (hy : y ∈ χ.target) : (χ ∘ e.symm) ((e ∘ χ.symm) y) = y := by
    change χ (e.symm (e (χ.symm y))) = y
    rw [e.symm_apply_apply,χ.right_inv hy]
  refine local_inverse_invertible (g := χ ∘ e.symm)
    ((hs.contDiffAt (χ.open_target.mem_nhds hz)).differentiableAt (by simp))
    ((hi.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp)) (hl hz) ?_ ?_
  · filter_upwards [χ.open_target.mem_nhds hz] with y hy using hl hy
  · filter_upwards [ho.mem_nhds hm] with y hy
    change e (χ.symm (χ (e.symm y))) = y
    rw [χ.left_inv hy,e.apply_symm_apply]

theorem chart_rep {s : ℝ} (hs : s ∈ K.carrier) {y : N} (hy : y ∈ χ.source) {b : K × Space}
    (hb : label e a (s,y) ∈ (extChartAt A b).source) :
    ∃ R : NormalLapse.Rep A K (label e a) χ b, (s,χ y) ∈ R.D := by
  obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp (K.preferred b.1).open_source
  have hv (r : ℝ) (hr : r ∈ K.carrier) (x : N) :
      label e a (r,x) ∈ (extChartAt A b).source ↔ r ∈ V := by
    rw [label_mem e a hr,mem_source,← he]
    rfl
  obtain ⟨hc,hi⟩ := chart_label e hχ
  have hf : ContDiffOn ℝ ∞ (fun z : ℝ × Space => (z.1,(e ∘ χ.symm) z.2)) (V ×ˢ χ.target) :=
    contDiffOn_fst.prodMk (hc.comp contDiffOn_snd fun _ hz => hz.2)
  refine ⟨⟨V ×ˢ χ.target,fun z => fwd b (z.1,(e ∘ χ.symm) z.2),hV.prod χ.open_target,
    (fwd_smooth b).comp_contDiffOn hf,fun r hr x _ hz => (hv r hr x).mpr hz.1,
    fun r hr x hx hz => ?_,fun z hz => ?_⟩,⟨(hv s hs y).mp hb,χ.map_source hy⟩⟩
  · rw [chart_apply ((hv r hr x).mpr hz.1),label_mem e a hr]
    change fwd b (r,e (χ.symm (χ x))) = _
    rw [χ.left_inv hx]
    rfl
  · obtain ⟨L,hL⟩ := hi z.2 hz.1.2
    have h₂ : HasFDerivAt (e ∘ χ.symm) (L : Space →L[ℝ] Space) z.2 := hL ▸
      ((hc.contDiffAt (χ.open_target.mem_nhds hz.1.2)).differentiableAt (by simp)).hasFDerivAt
    have h₁ : HasFDerivAt (fun z : ℝ × Space => (z.1,(e ∘ χ.symm) z.2))
        (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr L : Event ≃L[ℝ] Event) :
          Event →L[ℝ] Event) z :=
      hasFDerivAt_fst.prodMk (h₂.comp z hasFDerivAt_snd)
    have h₀ := NormalizedPhase.fderiv_invertible ((fwd_smooth b).differentiable (by simp))
      ((bwd_smooth b).differentiable (by simp)) (bwd_fwd b) (fwd_bwd b) (z.1,(e ∘ χ.symm) z.2)
    have hd : fderiv ℝ (fun z : ℝ × Space => fwd b (z.1,(e ∘ χ.symm) z.2)) z = _ :=
      (((fwd_smooth b).differentiable (by simp) _).hasFDerivAt.comp z h₁).fderiv
    rw [hd]
    exact h₀.comp ⟨_,rfl⟩

omit hχ in
/-- The coordinates of a tangent vector in a product chart. -/
theorem chartD_fwd {b q : K × Space} (hq : q ∈ (extChartAt A b).source) (v : TangentSpace A q) :
    chartD A b q v = fderiv ℝ (fwd b) (incl q) (dι q v) := by
  have h := (((fwd_smooth b).differentiable (by simp) (bwd b (extChartAt A b q))).hasFDerivAt.comp _
    ((bwd_smooth b).differentiable (by simp) (extChartAt A b q)).hasFDerivAt).fderiv
  rw [show fwd b ∘ bwd b = id from funext (fwd_bwd b),fderiv_id,bwd_chart hq] at h
  rw [incl_deriv hq]
  exact DFunLike.congr_fun h (chartD A b q v)

end ReferenceCut

namespace NormalizedPhase.Product

open ReferenceCut

variable {τ m : ℝ} {I : Set ℝ} (P : Product τ m I) {K : Time.Domain} (hK : K.carrier ⊆ I)
    {N : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    (e : N ≃ₘ^∞⟮S,S⟯ Space) (a : K)

/-- The cut with its clock is the normal product of its interval and any label manifold. -/
theorem cut_product :
    NormalLapse.Product (V := Space) A (P.cutField hK) K (cutClock K) (label e a) where
  dimension := by rw [finrank_prod,finrank_self,finrank_euclideanSpace_fin]
  spatial := finrank_euclideanSpace_fin
  metric := P.cut_lorentzian hK
  atlas := transitions
  clock := cut_clock
  timelike := P.cut_timelike hK
  embedding := by
    rw [show (fun q : K × N => label e a (q.1,q.2)) = Prod.map id e from funext (label_coe e a)]
    exact Topology.IsEmbedding.id.prodMap e.toHomeomorph.isEmbedding
  onto q := ⟨(q.1,e.symm q.2),(label_coe e a (q.1,e.symm q.2)).trans
    (Prod.ext rfl (e.apply_symm_apply q.2))⟩
  level s hs x := by rw [label_mem e a hs]; rfl
  chart χ hχ s hs x hx b hb := chart_rep e a hχ hs hx hb
  velocity s hs x b hb := by
    obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp (K.preferred b.1).open_source
    have hv (r : ℝ) (hr : r ∈ K.carrier) :
        label e a (r,x) ∈ (extChartAt A b).source ↔ r ∈ V := by
      rw [label_mem e a hr,mem_source,← he]
      rfl
    have hi (r : ℝ) (hr : r ∈ K.carrier) : incl (label e a (r,x)) = (r,e x) := by
      rw [label_mem e a hr]
      rfl
    rw [chartD_fwd hb,P.cut_velocity hK,hi s hs]
    have hd := ((fwd_smooth b).differentiable (by simp) (s,e x)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s (e x)))
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ hs
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (hV.mem_nhds ((hv s hs).mp hb))] with r hr hrV
    rw [chart_apply ((hv r hr).mpr hrV),hi r hr]
    rfl

end NormalizedPhase.Product

end Curvature.Optical
