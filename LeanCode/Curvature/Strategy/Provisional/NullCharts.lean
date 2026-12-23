import Curvature.Optical.ShortNull.Leaf
import Curvature.Strategy.Provisional.JointPhase
import Curvature.Strategy.Provisional.Labels

/-!
# Leaf charts and null slabs of a transported chart

For `st:fd152-2:angular-data` and the charts (1), (4) of `st:short-null:setting`. A full chart of a
signed phase with comparison D gives a leaf chart of constant D on every closed slice. Its
restriction to a level c is the transported chart of a short null slab of constant D, with the
generator `T + V`: the velocity `nV` of the chart gives `∂_t = n(T + V)`, and the phase is constant
on the level. This covers the graph and the angular charts.
-/

open Filter Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.Lapse (Framed slab)
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock cut_clock)
open Optical.ShortNull (Strip)
open Parabolic (spatialDeriv)

set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "R₂" => EuclideanSpace ℝ (Fin 2)
local notation "𝓒" => 𝓘(ℝ,ℝ × EuclideanSpace ℝ (Fin 2))

namespace FaceChart

/-! ### Slices -/

section Slices
variable {S D t : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere} (C : FaceChart T σ θ)

/-- The slice `X_t` of a chart as a diffeomorphism. -/
def slice (ht : t ∈ Icc 0 S) : FaceLabels ≃ₘ[ℝ] Space where
  toFun q := C.X (t,q)
  invFun x := C.inverse (t,x)
  left_inv := C.slices.right t ht
  right_inv := C.slices.left t ht
  contMDiff_toFun := (C.smooth.spatial ht).contMDiff
  contMDiff_invFun := (C.slices.smooth.spatial ht).contMDiff

theorem slice_apply (ht : t ∈ Icc 0 S) (q : FaceLabels) : C.slice ht q = C.X (t,q) := rfl

theorem slice_symm (ht : t ∈ Icc 0 S) (x : Space) : (C.slice ht).symm x = C.inverse (t,x) := rfl

/-- Two charts whose inverses agree on the closed slices are equal there. -/
theorem X_congr {C C' : FaceChart T σ θ}
    (h : ∀ t ∈ Icc 0 S, ∀ x, C.inverse (t,x) = C'.inverse (t,x)) (ht : t ∈ Icc 0 S)
    (q : FaceLabels) : C.X (t,q) = C'.X (t,q) := by
  have h₁ := C'.slices.left t ht (C.X (t,q))
  rw [← h t ht,C.slices.right t ht] at h₁
  exact h₁.symm

/-- The comparison depends only on the labels of the closed slices. -/
theorem comparison_congr {C C' : FaceChart T σ θ}
    (h : ∀ t ∈ Icc 0 S, ∀ x, C.inverse (t,x) = C'.inverse (t,x)) (hC : C.Comparison D) :
    C'.Comparison D := by
  intro t ht q w
  have he : (fun q => C'.X (t,q)) = fun q => C.X (t,q) := funext fun q => (X_congr h ht q).symm
  have hm : C'.metric (t,q) w w = C.metric (t,q) w w := by
    rw [metric_apply,metric_apply]
    change T.slab.slice (t,C'.X (t,q)) (fderiv ℝ (fun q => C'.X (t,q)) q w)
      (fderiv ℝ (fun q => C'.X (t,q)) q w) = _
    rw [he,← X_congr h ht q]
    rfl
  rw [hm]
  exact hC t ht q w

/-- **Definition** `st:short-null:setting` (4). A slice of a chart with comparison D is a leaf chart
of constant D for the phase `v_σ(t,·,θ)`. -/
def leafChart (hD : 1 ≤ D) (hC : C.Comparison D) (ht : t ∈ Icc 0 S) :
    ShortNull.LeafChart 𝓘(ℝ,Space) (T.slab.h t) (fun x => T.v σ (t,x) θ) D where
  riemannian := T.slab.riemannian t ht
  one_le := hD
  map := C.slice ht
  level := C.level t ht
  bounds z u := by
    rw [mfderiv_eq_fderiv]
    exact hC t ht z u

theorem leafChart_map (hD : 1 ≤ D) (hC : C.Comparison D) (ht : t ∈ Icc 0 S) (z : FaceLabels) :
    (C.leafChart hD hC ht).map z = C.X (t,z) := rfl

end Slices

/-! ### Levels -/

section Levels
variable {S D : ℝ} {B : Framed S} {Q : PhasePair B} {hS : S ≤ 1} {hv : B.Vacuum} {hm : B.Maximal}
    {σ : Sign} {θ : Sphere} (C : FaceChart (Q.transported hS hv hm) σ θ) (c : ℝ) {p : ℝ × R₂}

local notation "𝓣" => Q.transported hS hv hm

/-- The point `(t,X_t(c,y))` of the closed product. The time is projected to `[0,S]`. -/
def point (p : ℝ × R₂) : B.times × Space :=
  (⟨(projIcc 0 S B.length.le p.1).val,(projIcc 0 S B.length.le p.1).property⟩,C.X (p.1,(c,p.2)))

theorem incl_point (hp : p ∈ Strip 0 S) : incl (C.point c p) = C.face c p := by
  refine Prod.ext ?_ rfl
  change (projIcc 0 S B.length.le p.1).val = p.1
  rw [projIcc_of_mem B.length.le hp.1]

theorem label_smooth : ContDiff ℝ ∞ fun p : ℝ × R₂ => ((p.1,(c,p.2)) : ℝ × FaceLabels) :=
  contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)

theorem face_smooth : ContDiffOn ℝ ∞ (C.face c) (Strip 0 S) :=
  contDiffOn_fst.prodMk (C.smooth.smooth.comp (label_smooth c).contDiffOn
    fun _ hp => ⟨hp.1,mem_univ _⟩)

theorem point_smooth : ContMDiffOn 𝓒 A ∞ (C.point c) (Strip 0 S) := fun p hp =>
  smooth_into (((C.face_smooth c).contMDiffOn p hp).congr (fun _ hq => C.incl_point c hq)
    (C.incl_point c hp))

theorem point_extension (hp : p ∈ Strip 0 S) {b : B.times × Space}
    (hb : C.point c p ∈ (extChartAt A b).source) :
    Coarea.ExtendsAt ∞ (Strip 0 S) p (extChartAt A b ∘ C.point c) := by
  obtain ⟨W,f,ho,hw,hf,he⟩ := (C.smooth (p.1,(c,p.2)) ⟨hp.1,mem_univ _⟩).open_extension
  refine chart_extension hp ⟨fun y => (y.1,f (y.1,(c,y.2))),
    (fun y : ℝ × R₂ => ((y.1,(c,y.2)) : ℝ × FaceLabels)) ⁻¹' W,
    ho.preimage (label_smooth c).continuous,hw,contDiff_fst.contDiffOn.prodMk
      (hf.comp (label_smooth c).contDiffOn fun _ h => h),fun y hy => ?_⟩ hb
  rw [Function.comp_apply,C.incl_point c hy.1]
  exact Prod.ext rfl (he ⟨⟨hy.1.1,mem_univ _⟩,hy.2⟩)

/-- The derivative of the chart of a level within the closed strip. -/
theorem face_deriv (hp : p ∈ Strip 0 S) (s : ℝ) (w : R₂) :
    fderivWithin ℝ (C.face c) (Strip 0 S) p (s,w) =
      (s,s • rayVelocity (𝓣) σ θ (C.face c p) + spatialDeriv C.X (p.1,(c,p.2)) (0,w)) := by
  have hd := ((C.face_smooth c).differentiableOn (by simp) p hp).hasFDerivWithinAt
  set F := fderivWithin ℝ (C.face c) (Strip 0 S) p
  have h1 : F (1,0) = (1,rayVelocity (𝓣) σ θ (C.face c p)) := by
    have hk : HasDerivWithinAt (fun s => ((s,p.2) : ℝ × R₂)) (1,0) (Icc 0 S) p.1 :=
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).hasDerivWithinAt
    have hc := hd.comp_hasDerivWithinAt (f := fun s => ((s,p.2) : ℝ × R₂)) p.1 hk
      fun s hs => ⟨hs,mem_univ _⟩
    have hv := ((hasDerivAt_id p.1).hasDerivWithinAt (s := Icc 0 S)).prodMk
      (C.velocity (c,p.2) p.1 hp.1)
    exact (uniqueDiffOn_Icc B.length p.1 hp.1).eq_deriv _ hc hv
  have h2 : F (0,w) = (0,spatialDeriv C.X (p.1,(c,p.2)) (0,w)) := by
    have hk : HasFDerivWithinAt (fun y : R₂ => ((p.1,y) : ℝ × R₂)) (.inr ℝ ℝ R₂) univ p.2 :=
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).hasFDerivWithinAt
    have hc := (hd.comp (f := fun y : R₂ => ((p.1,y) : ℝ × R₂)) (s := univ) p.2 hk
      fun y _ => ⟨hp.1,mem_univ _⟩).hasFDerivAt univ_mem
    have he := ((C.smooth.spatial hp.1).differentiable (by simp) (c,p.2)).hasFDerivAt.comp
      p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) c p.2)
    exact DFunLike.congr_fun (hc.unique ((hasFDerivAt_const p.1 p.2).prodMk he)) w
  rw [show ((s,w) : ℝ × R₂) = s • ((1:ℝ),(0:R₂)) + (0,w) by simp,map_add,map_smul,h1,h2]
  ext1 <;> simp

/-- The derivative on the closed product, in the coordinates of the slab. -/
theorem point_deriv (hp : p ∈ Strip 0 S) (v : ℝ × R₂) :
    dι (C.point c p) (mfderivWithin 𝓒 A (C.point c) (Strip 0 S) p v) =
      fderivWithin ℝ (C.face c) (Strip 0 S) p v := by
  have hu : UniqueMDiffWithinAt 𝓒 (Strip 0 S) p :=
    (ClosedData.unique B.length p hp).uniqueMDiffWithinAt
  have hs := (C.point_smooth c p hp).mdifferentiableWithinAt (by simp)
  have hc := mfderivWithin_comp p
    ((incl_mdifferentiable (C.point c p)).mdifferentiableAt.mdifferentiableWithinAt (s := univ))
    hs (fun _ _ => mem_univ _) hu
  have he : EqOn (incl ∘ C.point c) (C.face c) (Strip 0 S) := fun _ hq => C.incl_point c hq
  rw [mfderivWithin_univ,mfderivWithin_congr he (he hp),mfderivWithin_eq_fderivWithin] at hc
  exact (DFunLike.congr_fun hc v).symm

/-- The velocity of the chart of a level is `n(T + V)`. -/
theorem point_velocity (hp : p ∈ Strip 0 S) :
    mfderivWithin 𝓒 A (C.point c) (Strip 0 S) p ((1,0) : ℝ × R₂) =
      lapse A B.field (cutClock B.times) (C.point c p) •
        (Q.strichartz σ).ell (C.point c p) θ := by
  have hn : B.n (C.face c p) ≠ 0 := by
    rw [← C.incl_point c hp]
    exact (B.slabMetric.n_pos (incl_mem (C.point c p))).ne'
  refine (incl_invertible _).injective ?_
  rw [C.point_deriv c hp,C.face_deriv c hp,map_smul,Q.strichartz_ell σ hS hv hm,
    B.slabMetric.lapse_eq]
  change _ = B.n (incl (C.point c p)) • _
  rw [C.incl_point c hp,smul_add]
  refine Prod.ext ?_ ?_
  · change (1:ℝ) = B.n (C.face c p) * (B.n (C.face c p))⁻¹ + B.n (C.face c p) * 0
    rw [mul_inv_cancel₀ hn,mul_zero,add_zero]
  · change (1:ℝ) • (B.n (C.face c p) • (𝓣).V σ (C.face c p) θ) +
      spatialDeriv C.X (p.1,(c,p.2)) (0 : ℝ × R₂) = B.n (C.face c p) • (0 : Space) +
        B.n (C.face c p) • (𝓣).V σ (C.face c p) θ
    rw [map_zero,one_smul,smul_zero,add_zero,zero_add]

/-- The generator is orthogonal to the tangent vectors of a level. -/
theorem point_orthogonal (hp : p ∈ Strip 0 S) (v : ℝ × R₂) :
    B.field (C.point c p) ((Q.strichartz σ).ell (C.point c p) θ)
      (mfderivWithin 𝓒 A (C.point c) (Strip 0 S) p v) = 0 := by
  have hd : UniqueDiffWithinAt ℝ (Strip 0 S) p := ClosedData.unique B.length p hp
  have hu : SmoothScalar A fun q => Q.joint σ (q,θ) := (Q.signed σ θ).smooth_u
  have he : EqOn ((fun q => Q.joint σ (q,θ)) ∘ C.point c) (fun _ => σ.val * c) (Strip 0 S) := by
    intro q hq
    have hl : (𝓣).v σ (incl (C.point c q)) θ = c := by
      rw [C.incl_point c hq]
      exact C.level q.1 hq.1 (c,q.2)
    have hj : Q.joint σ (C.point c q,θ) = σ.val * (𝓣).v σ (incl (C.point c q)) θ := by
      change _ = σ.val * (σ.val * _)
      rw [← mul_assoc,TransportedDatum.sign_sq,one_mul]
      rfl
    exact hj.trans (congrArg (σ.val * ·) hl)
  have hh := mfderiv_comp_mfderivWithin p (hu.mdifferentiable _)
    ((C.point_smooth c p hp).mdifferentiableWithinAt (by simp)) hd.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin,fderivWithin_congr he (he hp),fderivWithin_const_apply] at hh
  exact ((Q.strichartz σ).kernel_iff B.slabMetric.temporal _ θ _).mp
    (DFunLike.congr_fun hh v).symm

/-- The section metric of the chart of a level is the pull-back metric on the planar labels. -/
theorem point_metric (hp : p ∈ Strip 0 S) (v : R₂) :
    B.field (C.point c p) (mfderivWithin 𝓒 A (C.point c) (Strip 0 S) p ((0,v) : ℝ × R₂))
      (mfderivWithin 𝓒 A (C.point c) (Strip 0 S) p ((0,v) : ℝ × R₂)) =
        C.metric (p.1,(c,p.2)) (0,v) (0,v) := by
  have hx : dι (C.point c p) (mfderivWithin 𝓒 A (C.point c) (Strip 0 S) p ((0,v) : ℝ × R₂)) =
      ((0:ℝ),spatialDeriv C.X (p.1,(c,p.2)) (0,v)) := by
    rw [C.point_deriv c hp,C.face_deriv c hp,zero_smul,zero_add]
  refine (congrArg₂ (fun x y => B.metric (incl (C.point c p)) x y) hx hx).trans ?_
  rw [B.metric_apply,C.incl_point c hp]
  simp only [mul_zero,zero_add]
  rfl

theorem point_image : C.point c '' Strip 0 S = {q | (𝓣).v σ (incl q) θ = c} := by
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    change (𝓣).v σ (incl (C.point c p)) θ = c
    rw [C.incl_point c hp]
    exact C.level p.1 hp.1 (c,p.2)
  · intro hq
    have ht : q.1.val ∈ Icc 0 S := q.1.property
    have h₁ : (C.inverse (incl q)).1 = c := (C.inverse_fst ht q.2).trans hq
    refine ⟨(q.1.val,(C.inverse (incl q)).2),⟨ht,mem_univ _⟩,incl_injective ?_⟩
    rw [C.incl_point c ⟨ht,mem_univ _⟩]
    refine Prod.ext rfl ?_
    change C.X (q.1.val,(c,(C.inverse (incl q)).2)) = q.2
    rw [← h₁]
    exact C.slices.left q.1.val ht q.2

theorem point_embedding : Topology.IsEmbedding ((Strip 0 S).restrict (C.point c)) := by
  have hc : Continuous fun q : B.times × Space => C.inverse (incl q) :=
    C.slices.smooth.smooth.continuousOn.comp_continuous incl_continuous incl_mem
  let f (q : B.times × Space) : Strip 0 S :=
    ⟨(q.1.val,(C.inverse (incl q)).2),q.1.property,mem_univ _⟩
  have hf : Continuous f := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_snd.comp hc)) _
  refine Function.LeftInverse.isEmbedding (f := f) ?_ hf (C.point_smooth c).continuousOn.restrict
  rintro ⟨p,hp⟩
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact congrArg (fun y : Event => y.1) (C.incl_point c hp)
  · change (C.inverse (incl (C.point c p))).2 = p.2
    rw [C.incl_point c hp]
    have h := congrArg (fun y : FaceLabels => y.2) (C.slices.right p.1 hp.1 (c,p.2))
    exact h

/-- **Definition** `st:short-null:setting` (1). The level c of a chart with comparison D is a short
null slab over `[0,S]` with the generator `T + V` and the transported chart
`(t,y) ↦ (t,X_t(c,y))` of constant D. -/
def nullSlab (hn : ∀ z ∈ slab S, B.n z ≤ 1) (hD : 1 ≤ D) (hC : C.Comparison D) :
    ShortNull.Slab A B.field (cutClock B.times) 0 S D where
  ambient := ⟨(PhasePair.time_slab B).dimension,transitions,(PhasePair.time_slab B).metric,
    cut_clock,(PhasePair.time_slab B).timelike⟩
  lt := B.length
  short := by linarith
  lapse_le q _ := by
    rw [B.slabMetric.lapse_eq]
    exact hn _ (incl_mem_slab q)
  one_le := hD
  carrier := {q | (𝓣).v σ (incl q) θ = c}
  L q := (Q.strichartz σ).ell q θ
  Ψ := C.point c
  embedding := C.point_embedding c
  image := C.point_image c
  extension _ hp _ hb := C.point_extension c hp hb
  over_time _ hp := congrArg Prod.fst (C.incl_point c hp)
  velocity _ hp := C.point_velocity c hp
  orthogonal _ hp v := C.point_orthogonal c hp v
  bounds p hp v := by
    have h := hC p.1 hp.1 (c,p.2) (0,v)
    rw [C.point_metric c hp]
    simpa using h

theorem nullSlab_chart (hn : ∀ z ∈ slab S, B.n z ≤ 1) (hD : 1 ≤ D) (hC : C.Comparison D)
    (hp : p ∈ Strip 0 S) :
    incl ((C.nullSlab c hn hD hC).Ψ p) = (p.1,C.X (p.1,(c,p.2))) := C.incl_point c hp

/-- The generator of the null slab is `T + V` with `V = b∇v_σ`. -/
theorem nullSlab_generator (hn : ∀ z ∈ slab S, B.n z ≤ 1) (hD : 1 ≤ D) (hC : C.Comparison D)
    (q : B.times × Space) : dι q ((C.nullSlab c hn hD hC).L q) =
      B.T (incl q) + (0,(𝓣).V σ (incl q) θ) := Q.strichartz_ell σ hS hv hm q θ

end Levels
end FaceChart
end Curvature.Strategy.Provisional
