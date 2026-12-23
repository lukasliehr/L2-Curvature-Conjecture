import Curvature.Geometry.CurvatureTransport
import Curvature.Geometry.MetricExtension
import Curvature.Geometry.RicciFrames
import Curvature.Optical.NormalizedPhase.Manifold.Slab

/-!
# The connection of a closed normal product in its coordinates

For `st:fm109-2:fixed-face-data`. The product manifold over a closed time interval has affine
charts. A smooth metric extending the product metric near one point of the slab therefore
gives the Levi-Civita derivative and the curvature of the manifold, and at points of the slab
its Christoffel symbols are the ones with derivatives within the slab, the caps included.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace.Ambient

open Angular (Space)
open Chart (Form Lin IsMetricOn christoffel curvatureOp composeGamma MetricPullbackOn)
open NormalData (Event)
open NormalizedPhase (Product)
open NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model

variable {τ m : ℝ} {I : Set ℝ} (P : Product τ m I) {q : P.domain × Space}
    {G : Event → Form Event} {V : Set Event} {z w : Event}

/-- The curvature operator of the product with derivatives within the slab. -/
def curvature (z : Event) : Lin Event (Lin Event (Lin Event Event)) :=
  let R := fderivWithin ℝ P.Γ P.slab z + composeGamma (P.Γ z)
  R - R.flip

/-- A smooth metric near z with the values of the product metric on the slab. -/
structure Germ (z : Event) (G : Event → Form Event) (V : Set Event) : Prop where
  mem : z ∈ V
  metric : IsMetricOn G V
  agrees : EqOn G P.metric (P.slab ∩ V)

theorem exists_germ (hz : z ∈ P.slab) : ∃ G V, Germ P z G V := by
  obtain ⟨U,f,ho,hu,hf,he⟩ := (P.smooth_metric_ext z hz).open_extension
  obtain ⟨V,G,hV,hs,hG,h,-⟩ := Chart.exists_metric_extension ho ⟨hz,hu⟩ hf
    (fun y hy u v => by rw [he hy]; exact P.metric_symm hy.1 u v)
    (by rw [he ⟨hz,hu⟩]; exact P.metric_invertible hz)
  exact ⟨G,V,hV,hG,fun y hy => (h hy).trans (he ⟨hy.1,hs hy.2⟩)⟩

variable {P}

theorem Germ.near (h : Germ P z G V) (hw : w ∈ V) : G =ᶠ[𝓝[P.slab] w] P.metric := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (h.metric.isOpen.mem_nhds hw)] with y hy hv
  exact h.agrees ⟨hy,hv⟩

theorem Germ.christoffel_eq (h : Germ P z G V) (hw : w ∈ P.slab ∩ V) :
    christoffel G w = P.Γ w := by
  have hd := (h.metric.smooth.contDiffAt (h.metric.isOpen.mem_nhds hw.2)).differentiableAt
    (by simp)
  have he : fderivWithin ℝ P.metric P.slab w = fderiv ℝ G w := by
    rw [← (h.near hw.2).fderivWithin_eq (h.agrees hw)]
    exact fderivWithin_eq_fderiv (P.unique w hw.1) hd
  rw [christoffel,Product.Γ,he,h.agrees hw]

theorem Germ.curvature_eq (h : Germ P z G V) (hw : w ∈ P.slab ∩ V) :
    curvatureOp (christoffel G) w = curvature P w := by
  have hd := (h.metric.smooth_christoffel.contDiffAt
    (h.metric.isOpen.mem_nhds hw.2)).differentiableAt (by simp)
  have hn : christoffel G =ᶠ[𝓝[P.slab] w] P.Γ := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (h.metric.isOpen.mem_nhds hw.2)] with y hy hv
    exact h.christoffel_eq ⟨hy,hv⟩
  have he : fderivWithin ℝ P.Γ P.slab w = fderiv ℝ (christoffel G) w := by
    rw [← hn.fderivWithin_eq (h.christoffel_eq hw)]
    exact fderivWithin_eq_fderiv (P.unique w hw.1) hd
  rw [curvatureOp,curvature,he,h.christoffel_eq hw]

/-- The germ in the affine chart at q. -/
def pulled (q : P.domain × Space) (G : Event → Form Event) (y : Event) : Form Event :=
  pullForm (fderiv ℝ (bwd q) y) (G (bwd q y))

theorem pulled_apply (q : P.domain × Space) (G : Event → Form Event) (y u v : Event) :
    pulled q G y u v = G (bwd q y) (fderiv ℝ (bwd q) y u) (fderiv ℝ (bwd q) y v) := rfl

theorem pulled_metric (hG : IsMetricOn G V) (q : P.domain × Space) :
    IsMetricOn (pulled q G) (bwd q ⁻¹' V) where
  isOpen := hG.isOpen.preimage (bwd_smooth q).continuous
  smooth := by
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ (bwd q)) (bwd q ⁻¹' V) :=
      ((bwd_smooth q).fderiv_right (m := ∞) (by simp)).contDiffOn
    have hg : ContDiffOn ℝ ∞ (fun y => G (bwd q y)) (bwd q ⁻¹' V) :=
      hG.smooth.comp (bwd_smooth q).contDiffOn fun _ h => h
    exact ((ContinuousLinearMap.compL ℝ Event Event ℝ).flip.contDiff.comp_contDiffOn hd).clm_comp
      (hg.clm_comp hd)
  symm y hy u v := by
    rw [pulled_apply,pulled_apply]
    exact hG.symm _ hy _ _
  invertible y hy := by
    refine Chart.Form.invertible_of_injective fun u v huv => (bwd_invertible q y).injective ?_
    refine (hG.invertible _ hy).injective (ContinuousLinearMap.ext fun x => ?_)
    obtain ⟨x,rfl⟩ := (bwd_invertible q y).surjective x
    exact DFunLike.congr_fun huv x

theorem Germ.pullback (h : Germ P z G V) (q : P.domain × Space) :
    MetricPullbackOn (bwd q) (pulled q G) G (bwd q ⁻¹' V) (bwd q ⁻¹' V) V where
  source := pulled_metric h.metric q
  target := h.metric
  smooth := (bwd_smooth q).contDiffOn
  unique := (h.metric.isOpen.preimage (bwd_smooth q).continuous).uniqueDiffOn
  subset := Subset.rfl
  mapsTo := fun _ hy => hy
  dim := rfl
  metric := fun _ _ _ _ => rfl

/-- The germ represents the metric of the manifold in the chart at q. -/
theorem Germ.representative (h : Germ P (incl q) G V) :
    MetricRepresentative A P.field q q (pulled q G) (bwd q ⁻¹' V) where
  source := mem_extChartAt_source q
  mem := by rw [mem_preimage,bwd_chart (mem_extChartAt_source q)]; exact h.mem
  metric := pulled_metric h.metric q
  agrees := by
    rintro y ⟨hy,hU⟩
    obtain ⟨p,hp,rfl⟩ := (extChartAt A q).surjOn hy
    have hm : bwd q (extChartAt A q p) ∈ P.slab := by rw [bwd_chart hp]; exact incl_mem p
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    rw [Product.field_chart hp,pulled_apply,h.agrees ⟨hm,hU⟩]

variable {Y : ∀ q : P.domain × Space, TangentSpace A q} {F : Event → Event}

/-- A smooth extension of the components near one point represents the field in each chart. -/
theorem field_representative (hY : ∀ q, dι q (Y q) = F (incl q)) {a q : P.domain × Space}
    {f : Event → Event} {U : Set Event} (ho : IsOpen U) (hu : bwd a (extChartAt A a q) ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (he : EqOn f F (P.slab ∩ U)) :
    VectorRepresentative A Y a q (fun y => (fderiv ℝ (bwd a) y).inverse (f (bwd a y)))
      (bwd a ⁻¹' U) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ (bwd a)) := (bwd_smooth a).fderiv_right (m := ∞) (by simp)
  have hi : ContDiff ℝ ∞ fun y => (fderiv ℝ (bwd a) y).inverse := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    obtain ⟨e,h⟩ := bwd_invertible a y
    exact (h ▸ contDiffAt_map_inverse e).comp y hd.contDiffAt
  refine ⟨ho.preimage (bwd_smooth a).continuous,hu,
    hi.contDiffOn.clm_apply (hf.comp (bwd_smooth a).contDiffOn fun _ h => h),?_⟩
  rintro y ⟨hy,hU⟩
  obtain ⟨p,hp,rfl⟩ := (extChartAt A a).surjOn hy
  dsimp only
  rw [mem_preimage,bwd_chart hp] at hU
  rw [vectorEntry_apply hp,bwd_chart hp,he ⟨incl_mem p,hU⟩]
  refine (congrArg (fderiv ℝ (bwd a) (extChartAt A a p)).inverse ?_).trans
    ((bwd_invertible a _).inverse_apply_self _)
  rw [← hY p,incl_deriv hp]
  rfl

/-- A field of the manifold with the components of a smooth field of the slab is smooth. -/
theorem smooth_field (hF : Slab.Smooth I F) (hY : ∀ q, dι q (Y q) = F (incl q)) :
    SmoothField A Y := by
  intro q a hq
  obtain ⟨f,U,ho,hu,hf,he⟩ := extension (J := P.domain) hF hq
  exact ⟨_,_,field_representative hY ho hu hf he⟩

/-- The Levi-Civita derivative of the manifold in the coordinates of the slab. -/
theorem connection (hF : Slab.Smooth I F) (hY : ∀ q, dι q (Y q) = F (incl q))
    (q : P.domain × Space) (v : TangentSpace A q) :
    dι q (P.lorentzian.toSmoothMetric.vectorDerivative Y q v) = P.cov F (incl q) (dι q v) := by
  have hq := mem_extChartAt_source (I := A) q
  have hs : incl q ∈ P.slab := incl_mem q
  obtain ⟨G,V,h⟩ := exists_germ P hs
  obtain ⟨f,U,ho,hu,hf,he⟩ := extension (J := P.domain) hF hq
  have hR := field_representative hY ho hu hf he
  have H := P.lorentzian.toSmoothMetric.vectorDerivative_eval transitions (smooth_field hF hY)
    h.representative hR v
  have hx : extChartAt A q q ∈ bwd q ⁻¹' V := h.representative.mem
  have hpt := bwd_chart hq
  have hu' : incl q ∈ U := by rwa [hpt] at hu
  have hfd : DifferentiableAt ℝ f (bwd q (extChartAt A q q)) :=
    (hf.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)
  have K := (h.pullback q).direction_map (Y' := f)
    (fun z _ => (bwd_invertible q z).self_apply_inverse _) hx
    ((hR.smooth.contDiffAt (hR.isOpen.mem_nhds hR.mem)).differentiableAt (by simp)) hfd
    (chartD A q q v)
  have hd : ∀ w : TangentSpace A q, fderiv ℝ (bwd q) (extChartAt A q q) (chartD A q q w) =
      dι q w := fun w => by rw [incl_deriv hq]; rfl
  have hF' : fderivWithin ℝ F P.slab (incl q) = fderiv ℝ f (incl q) := by
    have hn : f =ᶠ[𝓝[P.slab] incl q] F := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hu')] with y a b
      exact he ⟨a,b⟩
    rw [← hn.fderivWithin_eq (he ⟨hs,hu'⟩)]
    exact fderivWithin_eq_fderiv (P.unique _ hs) (hpt ▸ hfd)
  rw [← hd,H,K,hd,hpt,h.christoffel_eq ⟨hs,h.mem⟩,he ⟨hs,hu'⟩,P.cov_apply,hF']

/-- The curvature of the manifold in the coordinates of the slab. -/
theorem mixed (q : P.domain × Space) (u v w : TangentSpace A q) :
    dι q (P.lorentzian.toSmoothMetric.mixed q u v w) =
      curvature P (incl q) (dι q u) (dι q v) (dι q w) := by
  have hq := mem_extChartAt_source (I := A) q
  have hs : incl q ∈ P.slab := incl_mem q
  obtain ⟨G,V,h⟩ := exists_germ P hs
  have H := P.lorentzian.toSmoothMetric.mixed_eq transitions h.representative u v w
  have hd : ∀ w : TangentSpace A q, fderiv ℝ (bwd q) (extChartAt A q q) (chartD A q q w) =
      dι q w := fun w => by rw [incl_deriv hq]; rfl
  rw [← hd,H,(h.pullback q).curvatureOp_map h.representative.mem,hd,hd,hd,bwd_chart hq,
    h.curvature_eq ⟨hs,h.mem⟩]

theorem four (q : P.domain × Space) (u v z w : TangentSpace A q) :
    P.lorentzian.toSmoothMetric.four q u v z w =
      P.metric (incl q) (curvature P (incl q) (dι q u) (dι q v) (dι q w)) (dι q z) := by
  rw [SmoothMetric.lower_mixed,Product.field_apply,mixed]

/-- The manifold is a vacuum when the traces of the curvature vanish on the slab. -/
theorem vacuum {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℝ} (hε : ∀ i, ε i * ε i = 1)
    (b : Event → Basis ι ℝ Event)
    (hb : ∀ z ∈ P.slab, ∀ i j, P.metric z (b z i) (b z j) = if i = j then ε i else 0)
    (hR : ∀ z ∈ P.slab, ∀ X Y : Event,
      ∑ i, ε i * P.metric z (curvature P z (b z i) X Y) (b z i) = 0) :
    P.lorentzian.toSmoothMetric.Vacuum := by
  intro q
  have hs : incl q ∈ P.slab := incl_mem q
  obtain ⟨e,he⟩ := incl_invertible q
  have hv (X : Event) : dι q (e.symm X) = X := by rw [← he]; exact e.apply_symm_apply X
  let c : Basis ι ℝ (TangentSpace A q) := (b (incl q)).map e.symm.toLinearEquiv
  have hc (i : ι) : dι q (c i) = b (incl q) i := by
    rw [show c i = e.symm (b (incl q) i) from Basis.map_apply _ _ _]
    exact hv _
  have h := (P.lorentzian.toSmoothMetric.signed_traces (p := q) (b := c) hε fun i j => by
    rw [Product.field_apply,hc,hc]
    exact hb _ hs i j).1
  refine ContinuousMultilinearMap.ext fun v => ?_
  have hw : v = ![v 0,v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hw]
  refine (h (v 0) (v 1)).trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (hR _ hs (dι q (v 0)) (dι q (v 1))))
  rw [four,hc]

end Curvature.Optical.FixedFace.Ambient
