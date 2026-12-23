import Curvature.Optical.ReferenceCut.Labels
import Curvature.Optical.SignedPhase.Basic
import Curvature.Recovery.ProductData
import Curvature.Strategy.Bootstrap.Phases

/-!
# The normal product of a framed product

For Definition `st:fd178-1:datum`. The coordinates `(t,x)` of a framed product over `[a,b]` are a
normal product with `∂_t = n T`, up to both caps. The slab is time oriented with `T` in the future,
so the fixed phases of `st:fm145-1:fixed-phase` on this product need only the conditions on the
phase. The metric gradient of the clock is `-n⁻² ∂_t` and the spatial frame is tangent to the
slices.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Angular (Sphere planeAt)
open Connection (Setting)
open Connection.Temporal (ProductChart)
open Dispersive (Target angularD)
open Harmonic (X)
open Optical (FixedPhase opticalMap)
open Optical.NormalData (Event)
open Strategy (Sign)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t}

/-- The chart of `M` near a point as a function `f` of the product coordinates. The derivative of
`f` is invertible and takes the coordinates of a tangent vector to its components in the chart. -/
theorem product_inverse_deriv {Ω : Set Event} (P : ProductChart C Ω) (q a : M)
    (hq : q ∈ (extChartAt I a).source) :
    ∃ (f : Event → E) (U : Set Event), IsOpen U ∧ P.map q ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
      ∀ z, P.map z ∈ U → z ∈ (extChartAt I a).source ∧ f (P.map z) = extChartAt I a z ∧
        (fderiv ℝ f (P.map z)).IsInvertible ∧
        ∀ v : TangentSpace I z, fderiv ℝ f (P.map z) (P.dι z v) = chartD I a z v := by
  obtain ⟨f,U,hU,hm,hf,he⟩ := product_inverse P q a hq
  refine ⟨f,U,hU,hm,hf,fun z hz => ⟨(he z hz).1,(he z hz).2,?_⟩⟩
  have hs := (he z hz).1
  have hd : HasFDerivAt f (fderiv ℝ f (P.map z)) (P.map z) :=
    ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have h₁ : HasMFDerivAt I 𝓘(ℝ,E) (f ∘ P.map) z ((fderiv ℝ f (P.map z)).comp (P.dι z)) :=
    hd.hasMFDerivAt.comp z (P.etale.mdiff z).hasMFDerivAt
  have h₂ : HasMFDerivAt I 𝓘(ℝ,E) (f ∘ P.map) z (chartD I a z) := by
    refine (mdifferentiableAt_extChartAt
      (by rwa [← extChartAt_source I])).hasMFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [P.embedding.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hz)]
      with y hy using (he y hy).2
  have h₃ (v : TangentSpace I z) : fderiv ℝ f (P.map z) (P.dι z v) = chartD I a z v :=
    DFunLike.congr_fun (hasMFDerivAt_unique h₁ h₂) v
  refine ⟨?_,h₃⟩
  obtain ⟨L,hL⟩ := P.etale.invertible z
  obtain ⟨L',hL'⟩ := chartD_invertible I hs
  refine ⟨L.symm.trans L',ContinuousLinearMap.ext fun w => ?_⟩
  obtain ⟨v,rfl⟩ := L.surjective w
  have h₄ : L v = P.dι z v := DFunLike.congr_fun hL v
  rw [h₄]
  refine Eq.trans ?_ (h₃ v).symm
  rw [← h₄]
  change L' (L.symm (L v)) = _
  rw [L.symm_apply_apply]
  exact DFunLike.congr_fun hL' v

namespace FramedProduct

variable {a b Λ : ℝ} (P : FramedProduct C a b Λ)

/-- The time interval `[a,b]` as a time domain. -/
abbrev domain : Time.Domain := Time.Domain.closedInterval P.lt

/-- The point of the slab with the coordinates `(t,x)`. A time outside the interval is projected
to the nearest cap. -/
def point (z : ℝ × X) : M := P.leaf (projIcc a b P.lt.le z.1) z.2

theorem point_leaf (s : P.J) (x : X) : P.point (s.val,x) = P.leaf s x := by
  rw [point,projIcc_val]

theorem map_point {s : ℝ} (hs : s ∈ Icc a b) (x : X) : P.chart.map (P.point (s,x)) = (s,x) :=
  (congrArg P.chart.map (P.point_leaf ⟨s,hs⟩ x)).trans (P.chart.map_slice _ _)

theorem point_map (p : M) : P.point (P.chart.map p) = p :=
  P.chart.embedding.injective (P.map_point (P.chart.mem p).1 _)

/-- Every point lies on the leaf of its time. -/
theorem leaf_map (p : M) (hp : t p ∈ P.J.carrier) : P.leaf ⟨t p,hp⟩ (P.chart.map p).2 = p := by
  have h := P.point_map p
  have ht : (P.chart.map p).1 = t p := P.chart.clock p
  rwa [show P.chart.map p = (t p,(P.chart.map p).2) from Prod.ext ht rfl,
    P.point_leaf ⟨t p,hp⟩] at h

/-- The velocity `n T` of the clock is the coordinate field `∂_t`. -/
theorem velocity_coordinates (p : M) :
    P.chart.dι p (normalVelocity I g t p) = ((1:ℝ),(0:X)) := by
  have h := (P.coordinates p).1
  have he : normalVelocity I g t p = P.chart.pull (fun _ => ((1:ℝ),(0:X))) p := by
    rw [h,C.e_zero]
    rfl
  rw [he,P.chart.dι_pull]

/-- The product coordinates are a normal product of the slab. -/
theorem normalProduct : NormalLapse.Product (V := X) I g P.domain t P.point where
  dimension := C.dim
  spatial := finrank_euclideanSpace_fin
  metric := C.metric
  atlas := C.atlas
  clock := C.clock
  timelike := C.timelike
  embedding := by
    refine P.chart.embedding.of_comp_iff.mp ?_
    have he : P.chart.map ∘ (fun q : P.domain × X => P.point (q.1,q.2)) =
        Prod.map Subtype.val id := funext fun q => P.map_point q.1.property q.2
    rw [he]
    exact Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id
  onto p := ⟨(⟨(P.chart.map p).1,(P.chart.mem p).1⟩,(P.chart.map p).2),P.point_map p⟩
  level s hs x := by rw [← P.chart.clock,P.map_point hs x]
  chart χ hχ s hs x hx b' hb := by
    obtain ⟨f,U,hU,hm,hf,he⟩ := product_inverse_deriv P.chart _ b' hb
    rw [P.map_point hs x] at hm
    obtain ⟨hc,hi⟩ := Optical.ReferenceCut.chart_label (Diffeomorph.refl 𝓘(ℝ,X) X ∞) hχ
    let c : ℝ × X → Event := fun z => (z.1,(Diffeomorph.refl 𝓘(ℝ,X) X ∞ ∘ χ.symm) z.2)
    have hcs : ContDiffOn ℝ ∞ c (univ ×ˢ χ.target) :=
      contDiffOn_fst.prodMk (hc.comp contDiffOn_snd fun _ hz => hz.2)
    have ho : IsOpen ((univ ×ˢ χ.target) ∩ c ⁻¹' U) :=
      hcs.continuousOn.isOpen_inter_preimage (isOpen_univ.prod χ.open_target) hU
    have hx' {r : ℝ} {y : X} (hy : y ∈ χ.source) : c (r,χ y) = (r,y) :=
      Prod.ext rfl (χ.left_inv hy)
    refine ⟨⟨(univ ×ˢ χ.target) ∩ c ⁻¹' U,f ∘ c,ho,
      hf.comp (hcs.mono inter_subset_left) fun z hz => hz.2,fun r hr y hy hz => ?_,
      fun r hr y hy hz => ?_,fun z hz => ?_⟩,⟨⟨mem_univ _,χ.map_source hx⟩,?_⟩⟩
    · refine (he (P.point (r,y)) ?_).1
      rw [P.map_point hr _,← hx' hy]
      exact hz.2
    · have h := (he (P.point (r,y)) (by rw [P.map_point hr _,← hx' hy]; exact hz.2)).2.1
      rw [P.map_point hr _] at h
      rw [Function.comp_apply,hx' hy,h]
    · have hr : (c z).1 ∈ Icc a b := hz.1.1
      have h := (he (P.point (c z)) (by rw [P.map_point hr _]; exact hz.2.2)).2.2.1
      rw [P.map_point hr _] at h
      obtain ⟨L,hL⟩ := hi z.2 hz.1.2
      have h₂ : HasFDerivAt (Diffeomorph.refl 𝓘(ℝ,X) X ∞ ∘ χ.symm) (L : X →L[ℝ] X) z.2 := hL ▸
        ((hc.contDiffAt (χ.open_target.mem_nhds hz.1.2)).differentiableAt (by simp)).hasFDerivAt
      have h₁ : HasFDerivAt c (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr L : Event ≃L[ℝ] Event) :
          Event →L[ℝ] Event) z := hasFDerivAt_fst.prodMk (h₂.comp z hasFDerivAt_snd)
      have hd : fderiv ℝ (f ∘ c) z = _ := (((hf.contDiffAt (hU.mem_nhds hz.2.2)).differentiableAt
        (by simp)).hasFDerivAt.comp z h₁).fderiv
      rw [hd]
      exact h.comp ⟨_,rfl⟩
    · change c (s,χ x) ∈ U
      rw [hx' hx]
      exact hm
  velocity s hs x b' hb := by
    obtain ⟨f,U,hU,hm,hf,he⟩ := product_inverse_deriv P.chart _ b' hb
    have h := (he _ hm).2.2.2 (normalVelocity I g t (P.point (s,x)))
    rw [P.velocity_coordinates,P.map_point hs x] at h
    rw [P.map_point hs x] at hm
    rw [← h]
    have hd : HasDerivAt (fun r : ℝ => f (r,x)) (fderiv ℝ f (s,x) ((1:ℝ),(0:X))) s :=
      ((hf.contDiffAt (hU.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ hs
    have hc : ContinuousAt (fun r : ℝ => ((r,x) : Event)) s := by fun_prop
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (hc.preimage_mem_nhds (hU.mem_nhds hm))] with r hr hrU
    have h' := (he (P.point (r,x)) (by rw [P.map_point hr _]; exact hrU)).2.1
    rw [P.map_point hr _] at h'
    exact h'.symm

/-- The slab with its slices is time oriented, with `T` in the future. -/
theorem timeSlab : Dispersive.TimeSlab (V := X) I g P.domain t (fun _ => X) P.leaf
    C.orientation where
  toTemporalSlab := P.slab.temporal P.long
  atlas := C.atlas
  smooth_clock := C.clock
  onto := P.slab.image P.long
  past := C.past

/-- The metric gradient of the clock is `-n⁻² ∂_t`, it is timelike, and the opposite vector is in
the future. The spatial frame is tangent to the slices. -/
theorem gradient_clock (p : M) :
    gradient I g t p = -((lapse I g t p ^ 2)⁻¹ • P.chart.pull (fun _ => ((1:ℝ),(0:X))) p) ∧
    clockSquare I g t p < 0 ∧ C.orientation.future p (-gradient I g t p) ∧
    ∀ i : Fin 3, mvfderiv I t p (C.e i.succ p) = 0 := by
  have hn : lapse I g t p ≠ 0 :=
    (one_half_pos.trans_le (P.lapse_range p).1).ne'
  refine ⟨?_,C.timelike p,C.past p,fun i => ?_⟩
  · rw [(P.coordinates p).1,C.e_zero,normal,smul_smul,smul_smul,← neg_smul]
    have h : -((lapse I g t p ^ 2)⁻¹ * lapse I g t p * -lapse I g t p) = 1 := by
      field_simp
    rw [h,one_smul]
  · rw [P.chart.time_dι]
    exact congrArg Prod.fst (P.chart.frame_eq i p)

/-! ### Fixed phases on a framed product -/

/-- Two fixed phases of `st:fm145-1:fixed-phase` on the normal product, one for each sign, with the
same comparison number `K`. -/
def FixedPhases (u : Sign → M × Sphere → ℝ) (K : ℝ) : Prop := ∀ σ : Sign,
  FixedPhase (V := X) I g P.domain t (fun _ => X) P.leaf C.orientation P.point σ.val (u σ) a b K

/-- The conditions on the slab in the definition of a fixed phase hold on every framed product.
Only the conditions on the phase remain. -/
theorem fixedPhase {σ : ℝ} {u : M × Sphere → ℝ} {K : ℝ} (hu : Strichartz.Phase I g t σ u)
    (charts : ∀ (r : P.domain) (θ : Sphere), ∃ e : X ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,Target θ)⟯ Target θ,
      ⇑e = opticalMap P.leaf u r θ) (one_le : 1 ≤ K) (null_lapse : ∀ p θ, hu.b p θ ∈ Icc K⁻¹ K)
    (angular : ∀ p θ, ‖angularD (hu.b p) θ‖ ≤ K)
    (gram : ∀ p θ (ζ : planeAt θ),
      K⁻¹ * ‖ζ‖^2 ≤ g p (angularD (F := E) (hu.N p) θ ζ) (angularD (F := E) (hu.N p) θ ζ) ∧
        g p (angularD (F := E) (hu.N p) θ ζ) (angularD (F := E) (hu.N p) θ ζ) ≤ K * ‖ζ‖^2) :
    FixedPhase (V := X) I g P.domain t (fun _ => X) P.leaf C.orientation P.point σ u a b K where
  slab := P.timeSlab
  lt := P.lt
  short := P.width
  interval := rfl
  lapse_mem := P.lapse_range
  product := P.normalProduct
  phase := hu
  charts := charts
  one_le := one_le
  null_lapse := null_lapse
  angular := angular
  gram := gram

end FramedProduct

end Curvature.Recovery
