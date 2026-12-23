import Curvature.Geometry.SlabMetric.Space
import Curvature.Optical.SignedPhase.Charts
import Curvature.Optical.SignedPhase.Sign
import Curvature.Strategy.Provisional.CapJacobian
import Curvature.Strategy.Provisional.CapProjections

/-!
# The signed phases of a framed product as fixed optical phases

For `st:fd152-2:angular-data`. The phase `u_σ` of a pair is jointly smooth on the closed product
with the sphere and solves the signed equation. Its null lapse, unit normal and generator are the
fields b, `σV` and `T + V` of `v_σ = σu_σ` in the normal coordinates, and its angular Gram form is
that of V. Hence the pair gives fixed signed phase data as soon as the lapse lies between 1/2 and 1,
the angular labels are diffeomorphisms of the slices, and the lapse, its angular differential and
the Gram form are bounded.
-/

open Filter Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt ChartPlane)
open Dispersive (angularD angularGradient Target)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.Lapse (Framed slab)
open Optical.NormalData (Event Family Model Sign)
open Optical.NormalizedPhase (AngularBasis)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock cut_clock)

set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ}

/-! ### Smoothness on the closed product -/

/-- A jointly smooth function of time, space and angle on `J × ℝ³ × S²` is smooth on the product
manifold with its time faces. -/
theorem lift_smooth {J : Time.Domain} {U : Family} (h : Slab.SmoothParam Model J.carrier U) :
    SmoothScalar ((A).prod (𝓡 2)) fun z : (J × Space) × Sphere => U (z.1.1.val,z.1.2,z.2) := by
  rintro ⟨q,θ⟩ ⟨a,ν⟩ hq
  rw [extChartAt_prod] at hq
  obtain ⟨hq,hθ⟩ := hq
  have hθ' : θ ∈ (chartAt ChartPlane ν).source := by rwa [← extChartAt_source (𝓡 2)]
  have hg := Slab.product_iff.mp h (chartAt Space q.2) (chart_mem_maximalAtlas _)
    (chartAt ChartPlane ν) (chart_mem_maximalAtlas ν) q.1.val q.1.property q.2
    (mem_chart_source _ _) θ hθ'
  obtain ⟨O,f,ho,hO,hf,he⟩ := hg.open_extension
  let β : Event × ChartPlane → ℝ × Space × ChartPlane := fun z =>
    ((bwd a z.1).1,(bwd a z.1).2,z.2)
  have hβ : ContDiff ℝ ∞ β := by
    have hb := (bwd_smooth a).comp (contDiff_fst (𝕜 := ℝ) (E := Event) (F := ChartPlane))
    exact (contDiff_fst.comp hb).prodMk ((contDiff_snd.comp hb).prodMk contDiff_snd)
  have hc {z : (J × Space) × Sphere} (hz : z.1 ∈ (extChartAt A a).source) :
      β (extChartAt ((A).prod (𝓡 2)) (a,ν) z) =
        (z.1.1.val,z.1.2,chartAt ChartPlane ν z.2) := by
    rw [extChartAt_prod]
    change ((bwd a (extChartAt A a z.1)).1,(bwd a (extChartAt A a z.1)).2,_) = _
    rw [bwd_chart hz]
    rfl
  refine ⟨f ∘ β,β ⁻¹' O,ho.preimage hβ.continuous,?_,
    hf.comp hβ.contDiffOn fun _ h => h,fun z hz hU => ?_⟩
  · rw [mem_preimage,hc hq]
    exact hO
  · rw [extChartAt_prod] at hz
    rw [mem_preimage,hc hz.1] at hU
    have hO' : ((z.1.1.val,z.1.2,chartAt ChartPlane ν z.2) : ℝ × Space × ChartPlane) ∈
        Slab.side J.carrier (Space × ChartPlane) ∩ O := ⟨⟨z.1.1.property,mem_univ _⟩,hU⟩
    rw [Function.comp_apply,hc hz.1,he hO']
    have hs : z.2 ∈ (chartAt ChartPlane ν).source := by
      rw [← extChartAt_source (𝓡 2)]
      exact hz.2
    exact congrArg (fun ω' => U (z.1.1.val,z.1.2,ω')) ((chartAt ChartPlane ν).left_inv hs)

namespace PhasePair
variable {B : Framed S} (Q : PhasePair B) (σ : Sign)

/-- The phase `u_σ` on the closed product and the sphere. -/
def joint (w : (B.times × Space) × Sphere) : ℝ := Q.u σ (w.1.1.val,w.1.2,w.2)

theorem joint_smooth : SmoothScalar ((A).prod (𝓡 2)) (Q.joint σ) :=
  lift_smooth (J := B.times) (Q.smooth σ)

/-- The phase `u_σ` is a phase of sign `σ` on the closed product. -/
theorem strichartz : Strichartz.Phase A B.field (cutClock B.times) σ.val (Q.joint σ) :=
  .of_equation B.slabMetric.temporal (Q.joint_smooth σ) σ.property
    (fun p θ => (Q.signed σ θ).slope_pos p) fun p θ => (Q.signed σ θ).signed p

/-! ### The optical fields -/

section Fields
variable (hS : S ≤ 1) (hv : B.Vacuum) (hm : B.Maximal) (q : B.times × Space) (θ : Sphere)

local notation "𝓣" => Q.transported hS hv hm

theorem strichartz_b : (Q.strichartz σ).b q θ = (𝓣).b σ (incl q) θ := by
  have hp : (incl q).1 ∈ Icc 0 S := q.1.property
  have h₁ : Coarea.slope A B.field (cutClock B.times) (Q.phase σ θ ∘ incl) q =
      B.product.length (incl q) (B.product.grad (incl q) (Q.phase σ θ)) :=
    slope_length (Q.phase_diff σ θ (incl_mem_slab q))
  have h₂ : B.product.grad (incl q) (Q.phase σ θ) = σ.val • (𝓣).raised σ (incl q) θ :=
    (𝓣).grad_u hp
  have h₃ : B.product.length (incl q) (σ.val • (𝓣).raised σ (incl q) θ) =
      ((𝓣).b σ (incl q) θ)⁻¹ := by
    refine ((𝓣).length_smul _ _).trans ?_
    rw [TransportedDatum.sign_abs,one_mul]
    exact ((𝓣).b_inv hp).symm
  refine (congrArg Inv.inv (h₁.trans ((congrArg _ h₂).trans h₃))).trans (inv_inv _)

theorem strichartz_N : dι q ((Q.strichartz σ).N q θ) = (0,σ.val • (𝓣).V σ (incl q) θ) := by
  have hp : (incl q).1 ∈ Icc 0 S := q.1.property
  have h₁ : dι q (Coarea.sliceGradient A B.field (cutClock B.times) (Q.phase σ θ ∘ incl) q) =
      (0,B.product.grad (incl q) (Q.phase σ θ)) :=
    slice_gradient (Q.phase_diff σ θ (incl_mem_slab q))
  have h₂ : B.product.grad (incl q) (Q.phase σ θ) = σ.val • (𝓣).raised σ (incl q) θ :=
    (𝓣).grad_u hp
  rw [Strichartz.Phase.N,map_smul,Q.strichartz_b σ hS hv hm]
  refine (congrArg ((𝓣).b σ (incl q) θ • ·) (h₁.trans (congrArg (Prod.mk 0) h₂))).trans ?_
  exact Prod.ext (smul_zero _) (smul_comm _ _ _)

/-- The generator is `L = T + V`. -/
theorem strichartz_ell : dι q ((Q.strichartz σ).ell q θ) =
    B.T (incl q) + (0,(𝓣).V σ (incl q) θ) := by
  rw [Strichartz.Phase.ell,map_add,map_smul,Q.strichartz_N σ hS hv hm,B.slabMetric.normal_eq]
  refine congrArg (B.T (incl q) + ·) (Prod.ext (smul_zero _) ?_)
  change σ.val • σ.val • (𝓣).V σ (incl q) θ = _
  rw [smul_smul,TransportedDatum.sign_sq,one_smul]

end Fields
end PhasePair

/-! ### The angular Gram form -/

section Gram
variable (T : TransportedDatum S) (σ : Sign)

/-- At a fixed point of the slab the unit normal `V = b∇v_σ` is smooth in the angle. -/
theorem normal_angle {p : Event} (hp : p.1 ∈ Icc 0 S) (θ : Sphere) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ,Space) ∞ (T.V σ p) θ := by
  have hn := PhaseSlab.normal_smooth (T.phase σ) (p := p) hp (mem_univ θ)
  rwa [show (fun ν => PhaseSlab.normal (T.phase σ) p ν) = fun ν => T.V σ p ν from
    funext fun ν => congrArg Prod.snd (T.phase_N hp)] at hn

/-- The form `G = g(d_ωN,d_ωN)` on the round tangent space, at a fixed point of the slab. -/
def angularGram (p : Event) (θ : Sphere) : planeAt θ →L[ℝ] planeAt θ →L[ℝ] ℝ :=
  (T.slab.slice p).bilinearComp (angularD (T.V σ p) θ) (angularD (T.V σ p) θ)

theorem angularGram_apply (p : Event) (θ : Sphere) (ζ ξ : planeAt θ) :
    angularGram T σ p θ ζ ξ =
      T.slab.slice p (angularD (T.V σ p) θ ζ) (angularD (T.V σ p) θ ξ) := rfl

/-- The bounds `K⁻¹ ≤ b ≤ K`, `|d_ωb| ≤ K` and `K⁻¹|ζ|² ≤ G(ζ,ζ) ≤ K|ζ|²` on the closed slab. -/
structure AngularComparison (K : ℝ) : Prop where
  one_le : 1 ≤ K
  null_lapse : ∀ p : Event, p.1 ∈ Icc 0 S → ∀ θ, T.b σ p θ ∈ Icc K⁻¹ K
  angular : ∀ p : Event, p.1 ∈ Icc 0 S → ∀ θ, ‖angularD (T.b σ p) θ‖ ≤ K
  gram : ∀ p : Event, p.1 ∈ Icc 0 S → ∀ θ (ζ : planeAt θ),
    K⁻¹ * ‖ζ‖^2 ≤ angularGram T σ p θ ζ ζ ∧ angularGram T σ p θ ζ ζ ≤ K * ‖ζ‖^2

end Gram

namespace PhasePair
variable {B : Framed S} (Q : PhasePair B) (σ : Sign)
    (hS : S ≤ 1) (hv : B.Vacuum) (hm : B.Maximal)

local notation "𝓣" => Q.transported hS hv hm

theorem strichartz_dN (q : B.times × Space) (θ : Sphere) (ζ : planeAt θ) :
    dι q (angularD (F := Event) ((Q.strichartz σ).N q) θ ζ) =
      (0,σ.val • angularD ((𝓣).V σ (incl q)) θ ζ) := by
  have hV := (normal_angle (𝓣) σ (p := incl q) q.1.property θ).mdifferentiableAt (by simp)
  obtain ⟨e,he⟩ := incl_invertible q
  let R : Space →L[ℝ] Event := (e.symm : Event →L[ℝ] TangentSpace A q).comp
    ((ContinuousLinearMap.inr ℝ ℝ Space).comp (σ.val • ContinuousLinearMap.id ℝ Space))
  have hN : ((Q.strichartz σ).N q : Sphere → Event) = R ∘ (𝓣).V σ (incl q) := by
    funext ν
    refine (incl_invertible q).injective ?_
    refine (Q.strichartz_N σ hS hv hm q ν).trans ?_
    change _ = dι q (e.symm (0,σ.val • (𝓣).V σ (incl q) ν))
    rw [← he]
    exact (e.apply_symm_apply _).symm
  have hd : angularD (F := Event) ((Q.strichartz σ).N q) θ ζ =
      R (angularD ((𝓣).V σ (incl q)) θ ζ) := by
    refine (congrArg (fun f : Sphere → Event => angularD f θ ζ) hN).trans ?_
    exact (Dispersive.angularD_comp R.differentiableAt hV ζ).trans (by rw [R.fderiv])
  refine (congrArg (dι q) hd).trans ?_
  change dι q (e.symm (0,σ.val • angularD ((𝓣).V σ (incl q)) θ ζ)) = _
  rw [← he]
  exact e.apply_symm_apply _

/-- The Gram form of the unit normal `N = σV` of `u_σ` is G. -/
theorem strichartz_gram (q : B.times × Space) (θ : Sphere) (ζ : planeAt θ) :
    B.field q (angularD (F := Event) ((Q.strichartz σ).N q) θ ζ)
      (angularD (F := Event) ((Q.strichartz σ).N q) θ ζ) = angularGram (𝓣) σ (incl q) θ ζ ζ := by
  let w := angularD ((𝓣).V σ (incl q)) θ ζ
  have h : B.metric (incl q) (0,σ.val • w) (0,σ.val • w) = B.g (incl q) w w := by
    rw [B.metric_apply]
    simp only [mul_zero,zero_add,map_smul,_root_.smul_apply,smul_eq_mul]
    rw [← mul_assoc,TransportedDatum.sign_sq,one_mul]
  refine Eq.trans ?_ h
  exact congrArg₂ (fun x y => B.metric (incl q) x y) (Q.strichartz_dN σ hS hv hm q θ ζ)
    (Q.strichartz_dN σ hS hv hm q θ ζ)

/-! ### Fixed signed phase data -/

/-- The phase `u_σ` gives fixed signed phase data over `[0,S]` with the comparison number K. -/
abbrev Fixed (K : ℝ) : Prop :=
  FixedPhase (V := Space) A B.field B.times (cutClock B.times) (fun _ => Space) slice
    B.slabMetric.temporal.orientation (SlabMetric.points ⟨0,le_rfl,B.length.le⟩) σ.val (Q.joint σ)
    0 S K

/-- The closed product as a time slab of the dispersive setting. -/
theorem time_slab (B : Framed S) :
    Dispersive.TimeSlab (V := Space) A B.field B.times (cutClock B.times) (fun _ => Space) slice
      B.slabMetric.temporal.orientation where
  toTemporalSlab := B.slabMetric.temporal
  atlas := transitions
  smooth_clock := cut_clock
  onto := by
    ext r
    exact ⟨by rintro ⟨q,rfl⟩; exact q.1.property,fun hr => ⟨(⟨r,hr⟩,0),rfl⟩⟩
  past := B.slabMetric.temporal.negative_gradient_future

/-- For a lapse in `[1/2,1]` the data are the global charts and the pointwise bounds. -/
theorem fixed_iff (hl : ∀ z ∈ slab S, B.n z ∈ Icc (1/2:ℝ) 1) {K : ℝ} : Q.Fixed σ K ↔
    (∀ (r : B.times) (θ : Sphere), ∃ e : Space ≃ₘ[ℝ] Target θ,
      ⇑e = opticalMap (P := fun _ => Space) slice (Q.joint σ) r θ) ∧
        AngularComparison (𝓣) σ K := by
  constructor
  · intro h
    refine ⟨h.charts,h.one_le,fun p hp θ => ?_,fun p hp θ => ?_,fun p hp θ ζ => ?_⟩
    · have he : (Q.strichartz σ).b (⟨p.1,hp⟩,p.2) θ = (𝓣).b σ p θ :=
        Q.strichartz_b σ hS hv hm (⟨p.1,hp⟩,p.2) θ
      rw [← he]
      exact h.null_lapse _ θ
    · have he : (Q.strichartz σ).b (⟨p.1,hp⟩,p.2) = (𝓣).b σ p :=
        funext fun ν => Q.strichartz_b σ hS hv hm (⟨p.1,hp⟩,p.2) ν
      rw [← he]
      exact h.angular _ θ
    · have he := Q.strichartz_gram σ hS hv hm (⟨p.1,hp⟩,p.2) θ ζ
      change _ = angularGram (𝓣) σ p θ ζ ζ at he
      rw [← he]
      exact h.gram _ θ ζ
  · rintro ⟨hc,hb⟩
    exact {
      slab := time_slab B
      lt := B.length
      short := by linarith
      interval := rfl
      lapse_mem := fun q => by
        rw [B.slabMetric.lapse_eq]
        exact hl _ (incl_mem_slab q)
      product := B.slabMetric.label_product _
      phase := Q.strichartz σ
      charts := hc
      one_le := hb.one_le
      null_lapse := fun q θ => by
        rw [Q.strichartz_b σ hS hv hm q θ]
        exact hb.null_lapse (incl q) q.1.property θ
      angular := fun q θ => by
        have he : (Q.strichartz σ).b q = (𝓣).b σ (incl q) :=
          funext (Q.strichartz_b σ hS hv hm q)
        rw [he]
        exact hb.angular (incl q) q.1.property θ
      gram := fun q θ ζ => by
        rw [Q.strichartz_gram σ hS hv hm q θ ζ]
        exact hb.gram (incl q) q.1.property θ ζ }

/-- The optical map of `u_σ` is `σ(v_σ,d_ωv_σ)` in the angular labels of any round basis. -/
theorem optical_labels (r : B.times) {θ : Sphere} (a : AngularBasis θ) (x : Space) :
    opticalMap (P := fun _ => Space) slice (Q.joint σ) r θ x =
      σ.val • planeLabels a (angularLabels (𝓣) σ a (r.val,x)) := by
  have h₁ : opticalMap (P := fun _ => Space) slice (fun w => σ.val * Q.joint σ w) r θ x =
      planeLabels a (angularLabels (𝓣) σ a (r.val,x)) := by
    rw [planeLabels_apply]
    refine congrArg (WithLp.toLp 2)
      (Prod.ext (angularLabels_fst (T := 𝓣) σ a (r.val,x)).symm ?_)
    refine a.repr.injective ?_
    change a.repr (angularGradient (fun ν => (𝓣).v σ (r.val,x) ν) θ) =
      a.repr (a.repr.symm (angularLabels (𝓣) σ a (r.val,x)).2)
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext i
    rw [a.repr_apply_apply,real_inner_comm,Dispersive.angularGradient_pair,angularLabels_snd]
  rw [← h₁,opticalMap_smul slice σ.val r θ ((Q.strichartz σ).angle_differentiable _ θ),smul_smul,
    TransportedDatum.sign_sq,one_smul]

/-- Angular labels which are diffeomorphisms give the global charts of the optical map. -/
theorem charts_of_labels {r : B.times} {θ : Sphere} (a : AngularBasis θ)
    (e : Space ≃ₘ[ℝ] FaceLabels) (he : ∀ x, e x = angularLabels (𝓣) σ a (r.val,x)) :
    ∃ e : Space ≃ₘ[ℝ] Target θ, ⇑e = opticalMap (P := fun _ => Space) slice (Q.joint σ) r θ := by
  have h₀ : σ.val ≠ 0 := by rcases σ.property with h | h <;> rw [h] <;> norm_num
  refine ⟨e.trans ((planeLabels a).trans (ContinuousLinearEquiv.smulLeft (R₁ := ℝ)
    (M₁ := Target θ) (Units.mk0 σ.val h₀))).toDiffeomorph,funext fun x => ?_⟩
  rw [Q.optical_labels σ hS hv hm r a x,← he x]
  rfl

end PhasePair

end Curvature.Strategy.Provisional
