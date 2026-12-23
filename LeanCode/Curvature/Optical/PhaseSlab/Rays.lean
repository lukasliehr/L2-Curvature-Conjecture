import Curvature.Geometry.IsometricPullbacks.Volume
import Curvature.Optical.PhaseSlab.AngularObjects
import Curvature.Optical.PhaseSlab.Faces
import Curvature.Optical.PhaseSlab.Weak

/-!
# The ray diffeomorphism of a face

For `st:geometry-scope:setting`. A face norm uses a smooth diffeomorphism `Ψ` from
`J × P_{t₀,s,ω}` onto the null hypersurface which preserves the time, has time vector `nL` and is
the identity at `t₀`. Smoothness on the product and on the hypersurface means local smooth
extension. At each time Ψ is a diffeomorphism of the sections, and the section area is the image
of the Riemannian area of the pulled-back section metric.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Optical.PhaseSlab

open AngularGeometry AngularGeometry.NormalSlab
open Coarea.RegularLevel (Free level)

/-- A smooth map with values in an embedded slice is smooth into the slice. -/
theorem lift_embedded {V N F W M' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    [TopologicalSpace M'] [ChartedSpace W M'] {S : Set M}
    (h : IsEmbeddedSlice (V := V) N F S) {f : M' → S} {x : M'}
    (hf : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ (fun y => (f y).val) x) :
    letI := h.charted
    ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,F) ∞ f x := by
  letI := h.charted
  letI := h.manifold
  let A := (h.2 (f x) (f x).property).choose
  have hp : f x ∈ A.source := (h.2 (f x) (f x).property).choose_spec
  let χ := A.coordinates (f x)
  have hc : χ ∈ maximalAtlas 𝓘(ℝ,F) ∞ S :=
    subset_maximalAtlas (show χ ∈ atlas F S from ⟨A,f x,rfl⟩)
  have hg : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ (fun y => A.chart (f y).val) x :=
    (contMDiffAt_of_mem_maximalAtlas A.smooth hp).comp x hf
  have ht : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,F) ∞ (fun y => χ (f y)) x :=
    A.project_smooth.contMDiff.contMDiffAt.comp x hg
  have hi := contMDiffAt_symm_of_mem_maximalAtlas hc (χ.map_source hp)
  refine (hi.comp x ht).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.eventually (A.chart.open_source.eventually_mem hp)] with y hy
  exact (χ.left_inv hy).symm

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A}

local notation "𝓢" => 𝓘(ℝ,E)
local notation "𝓕" => 𝓘(ℝ,Free E)

/-- The ray diffeomorphism `Ψ(t,x') = (t,flow(t,x'))` from `J × P_{t₀,s,ω}` onto `H_{s,ω}` with
inverse `(t,x) ↦ (t,back(t,x))`. The time vector `∂_tΨ = nL` has the slice component `nN`. -/
structure RayDiffeo (P : PositivePhase D G O) (t₀ s : ℝ) (θ : A) where
  flow : ℝ × M → M
  back : ℝ × M → M
  maps : ∀ t ∈ J.carrier, ∀ x ∈ cut P t₀ s θ, flow (t,x) ∈ cut P t s θ
  back_maps : ∀ t ∈ J.carrier, ∀ x ∈ cut P t s θ, back (t,x) ∈ cut P t₀ s θ
  left : ∀ t ∈ J.carrier, ∀ x ∈ cut P t₀ s θ, back (t,flow (t,x)) = x
  right : ∀ t ∈ J.carrier, ∀ x ∈ cut P t s θ, flow (t,back (t,x)) = x
  smooth : ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓢) 𝓢 ∞ flow (J.carrier ×ˢ cut P t₀ s θ)
  back_smooth : ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓢) 𝓢 ∞ back (sheet P s θ)
  initial : ∀ x ∈ cut P t₀ s θ, flow (t₀,x) = x
  velocity : ∀ t ∈ J.carrier, ∀ x ∈ cut P t₀ s θ,
    HasMFDerivWithinAt 𝓘(ℝ,ℝ) 𝓢 (fun r => flow (r,x)) J.carrier t
      (ContinuousLinearMap.toSpanSingleton ℝ
        (show E from D.n (t,flow (t,x)) • normal P (t,flow (t,x)) θ))

/-- The time vector of the ray diffeomorphism is `nL`. -/
theorem ray_vector (P : PositivePhase D G O) {p : ℝ × M} (hp : p.1 ∈ J.carrier) (θ : A) :
    ((1:ℝ),D.n p • normal P p θ) = D.n p • P.L p θ := by
  refine Prod.ext ?_ ?_
  · change 1 = D.n p * ((D.n p)⁻¹ + 0)
    rw [add_zero,mul_inv_cancel₀ (D.positive p.1 hp p.2).ne']
  · change _ = D.n p • ((0:E) + normal P p θ)
    rw [zero_add]

namespace RayDiffeo

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] {P : PositivePhase D G O} {t₀ s : ℝ}
    {θ : A} (R : RayDiffeo P t₀ s θ) {t : ℝ} (ht₀ : t₀ ∈ J.carrier) (ht : t ∈ J.carrier)
    (hθ : θ ∈ O)

/-- The map of sections at a fixed time. -/
def move (ht : t ∈ J.carrier) (x : Cut P t₀ s θ) : Cut P t s θ :=
  ⟨R.flow (t,x.val),mem_univ _,R.maps t ht _ x.property.2⟩

/-- At each time the ray diffeomorphism is a diffeomorphism of the sections. -/
def slice : letI := ((regular P ht₀ hθ).embedded s).charted
    letI := ((regular P ht hθ).embedded s).charted
    Diffeomorph 𝓕 𝓕 (Cut P t₀ s θ) (Cut P t s θ) ∞ :=
  letI := ((regular P ht₀ hθ).embedded s).charted
  letI := ((regular P ht hθ).embedded s).charted
  { toFun := R.move ht
    invFun := fun x => ⟨R.back (t,x.val),mem_univ _,R.back_maps t ht _ x.property.2⟩
    left_inv := fun x => Subtype.ext (R.left t ht _ x.property.2)
    right_inv := fun x => Subtype.ext (R.right t ht _ x.property.2)
    contMDiff_toFun := fun x => lift_embedded ((regular P ht hθ).embedded s) (by
      have h1 : ContMDiffAt 𝓕 (𝓘(ℝ,ℝ).prod 𝓢) ∞ (fun y : Cut P t₀ s θ => (t,y.val)) x :=
        contMDiffAt_const.prodMk (((regular P ht₀ hθ).embedded s).inclusion_smooth x)
      have hm : MapsTo (fun y : Cut P t₀ s θ => (t,y.val)) univ (J.carrier ×ˢ cut P t₀ s θ) :=
        fun y _ => ⟨ht,y.property.2⟩
      exact ((R.smooth (t,x.val) (hm (mem_univ x))).comp x h1.contMDiffWithinAt
        hm).contMDiffAt univ_mem)
    contMDiff_invFun := fun x => lift_embedded ((regular P ht₀ hθ).embedded s) (by
      have h1 : ContMDiffAt 𝓕 (𝓘(ℝ,ℝ).prod 𝓢) ∞ (fun y : Cut P t s θ => (t,y.val)) x :=
        contMDiffAt_const.prodMk (((regular P ht hθ).embedded s).inclusion_smooth x)
      have hm : MapsTo (fun y : Cut P t s θ => (t,y.val)) univ (sheet P s θ) :=
        fun y _ => ⟨ht,y.property.2⟩
      exact ((R.back_smooth (t,x.val) (hm (mem_univ x))).comp x h1.contMDiffWithinAt
        hm).contMDiffAt univ_mem) }

/-- The section metric at time t in the initial parameters. -/
def metric (R : RayDiffeo P t₀ s θ) (ht₀ : t₀ ∈ J.carrier) (hθ : θ ∈ O) (t : ℝ) :
    letI := ((regular P ht₀ hθ).embedded s).charted
    BilinearField 𝓕 (Cut P t₀ s θ) :=
  letI := ((regular P ht₀ hθ).embedded s).charted
  inducedField 𝓕 𝓢 (fun x : Cut P t₀ s θ => R.flow (t,x.val)) (D.h t)

/-- The pulled-back section metric is the pullback of the induced metric by `slice`. -/
theorem metric_eq : letI := ((regular P ht₀ hθ).embedded s).charted
    letI := ((regular P ht hθ).embedded s).charted
    inducedField 𝓕 𝓕 (R.slice ht₀ ht hθ)
      (inducedField 𝓕 𝓢 (Subtype.val : Cut P t s θ → M) (D.h t)) = R.metric ht₀ hθ t := by
  letI := ((regular P ht₀ hθ).embedded s).charted
  letI := ((regular P ht hθ).embedded s).charted
  funext x
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have hc := mfderiv_comp x
    (((regular P ht hθ).embedded s).inclusion_smooth.mdifferentiable (by simp)
      (R.slice ht₀ ht hθ x))
    ((R.slice ht₀ ht hθ).mdifferentiable (by simp) x)
  have he : (Subtype.val : Cut P t s θ → M) ∘ R.slice ht₀ ht hθ =
      fun x : Cut P t₀ s θ => R.flow (t,x.val) := rfl
  rw [he] at hc
  rw [metric,inducedField_apply,inducedField_apply,inducedField_apply,hc]
  rfl

include ht in
theorem metric_riemannian : letI := ((regular P ht₀ hθ).embedded s).charted
    IsRiemannian 𝓕 (R.metric ht₀ hθ t) := by
  letI := ((regular P ht₀ hθ).embedded s).charted
  letI := ((regular P ht₀ hθ).embedded s).manifold
  letI := ((regular P ht hθ).embedded s).charted
  letI := ((regular P ht hθ).embedded s).manifold
  have hi (x : Cut P t₀ s θ) : Function.Injective (mfderiv 𝓕 𝓕 (R.slice ht₀ ht hθ) x) :=
    ((R.slice ht₀ ht hθ).mfderivToContinuousLinearEquiv (by simp) x).injective
  have hg := (regular P ht hθ).induced s
  rw [← R.metric_eq ht₀ ht hθ]
  have hd : MDifferentiable 𝓕 𝓕 (R.slice ht₀ ht hθ) :=
    (R.slice ht₀ ht hθ).contMDiff.mdifferentiable (by simp)
  refine ⟨smooth_inducedField hg.toSmoothMetric hd
    (chartExtensions_of_smooth (R.slice ht₀ ht hθ).contMDiff)
    (inducedField_nondegenerate_of_positive hg.positive hi),fun x v hv => ?_⟩
  exact hg.positive _ _ fun h => hv ((map_eq_zero_iff _ (hi x)).mp h)

section Area

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The Riemannian area of the pulled-back section metric on the initial section. -/
def area (R : RayDiffeo P t₀ s θ) (ht₀ : t₀ ∈ J.carrier) (hθ : θ ∈ O) (t : ℝ) :
    Measure (Cut P t₀ s θ) :=
  letI := ((regular P ht₀ hθ).embedded s).charted
  letI := ((regular P ht₀ hθ).embedded s).manifold
  open Classical in
  if ht : t ∈ J.carrier then (R.metric_riemannian ht₀ ht hθ).toSmoothMetric.volumeMeasure
    (EuclideanSpace.basisFun (Fin (finrank ℝ E - 1)) ℝ) else 0

include ht in
/-- The section area at time t is the image of the area of the pulled-back section metric. -/
theorem area_eq : sectionArea P t s θ =
    (R.area ht₀ hθ t).map fun x : Cut P t₀ s θ => R.flow (t,x.val) := by
  letI := ((regular P ht₀ hθ).embedded s).charted
  letI := ((regular P ht₀ hθ).embedded s).manifold
  letI := ((regular P ht hθ).embedded s).charted
  letI := ((regular P ht hθ).embedded s).manifold
  have h := IsometricPullback.volume_comap (R.slice ht₀ ht hθ) (R.metric_riemannian ht₀ ht hθ)
    ((regular P ht hθ).induced s) (R.metric_eq ht₀ ht hθ)
    (EuclideanSpace.basisFun (Fin (finrank ℝ E - 1)) ℝ)
  have hm : Measurable (R.slice ht₀ ht hθ) := (R.slice ht₀ ht hθ).continuous.measurable
  have he : MeasurableEmbedding (R.slice ht₀ ht hθ) :=
    (R.slice ht₀ ht hθ).toHomeomorph.measurableEmbedding
  rw [sectionArea_eq P ht hθ,area,dif_pos ht]
  change ((regular P ht hθ).area s).map Subtype.val = _
  have hf : (fun x : Cut P t₀ s θ => R.flow (t,x.val)) = Subtype.val ∘ R.slice ht₀ ht hθ := rfl
  rw [hf,← Measure.map_map measurable_subtype_coe hm]
  refine congrArg _ ?_
  refine Eq.trans ?_ (congrArg (fun μ => Measure.map (R.slice ht₀ ht hθ) μ) h).symm
  have hr : range (R.slice ht₀ ht hθ) = univ := (R.slice ht₀ ht hθ).toEquiv.surjective.range_eq
  rw [he.map_comap,hr,Measure.restrict_univ]
  rfl

/-- Integration over the face in the initial parameters. The section integral uses the area of the
pulled-back section metric and is taken before the integral in time. -/
theorem lintegral_face [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] {f : ℝ × M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂face P s θ =
      ∫⁻ t in J.carrier, ∫⁻ x : Cut P t₀ s θ, f (t,R.flow (t,x.val)) ∂R.area ht₀ hθ t := by
  letI := ((regular P ht₀ hθ).embedded s).charted
  letI := ((regular P ht₀ hθ).embedded s).manifold
  rw [PhaseSlab.lintegral_face P hf]
  refine setLIntegral_congr_fun (carrier_measurable J) fun t ht => ?_
  letI := ((regular P ht hθ).embedded s).charted
  have hm : Measurable fun x : Cut P t₀ s θ => R.flow (t,x.val) :=
    measurable_subtype_coe.comp (R.slice ht₀ ht hθ).continuous.measurable
  have hg : Measurable fun x : M => f (t,x) := hf.comp measurable_prodMk_left
  rw [R.area_eq ht₀ ht hθ,lintegral_map hg hm]

end Area
end RayDiffeo

end Curvature.Optical.PhaseSlab
