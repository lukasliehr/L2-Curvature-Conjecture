import Curvature.Aggregation.PrefixData.Basic
import Curvature.Aggregation.SignedPrefix.Frames
import Curvature.Strategy.Provisional.Straightening

/-!
# Joint smoothness of the transported graph charts

For Lemma `st:fd147-3:cut-heat`. The slice maps `x ↦ (v_σ,d_ωv_σ)` are diffeomorphisms at time zero,
so the flow of `nN` and its inverse are smooth in time, space and angle up to the caps. At time zero
the graph labels in a smooth frame of the planes `ω^⊥` are smooth in the angle, and so is their
inverse. Composition with the flow gives this for the transported graph charts at all times.
-/

open Filter Set Module Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff InnerProductSpace Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation.PrefixHeat

open Angular (Space Sphere planeAt)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.NormalData (Event Sign Ψ)
open Optical.NormalizedPhase (AngularBasis SmoothAngles SmoothFrame join label
  slice_transport_angles)
open Strategy.Provisional
open TransportCap (Plane)

variable {S Λ : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} (L : LabelCharts h) (σ : Sign)

include L in
/-- The flow of `nN` from time zero and its inverse are smooth jointly with the angle. -/
theorem flow_angles :
    SmoothAngles (Icc 0 S) univ (fun z : ℝ × Space × Sphere => h.flow σ z.2.2 (z.1,z.2.1)) ∧
      SmoothAngles (Icc 0 S) univ
        fun z : ℝ × Space × Sphere => h.back σ z.2.2 (z.1,z.2.1) := by
  have h0 : ∀ θ ∈ (univ : Set Sphere), ∃ e : Space ≃ₘ[ℝ] PhaseSpace θ,
      ⇑e = Ψ (h.buffer σ).neg 0 θ := fun θ _ =>
    ⟨(L.angular σ θ 0).symm.trans (label (L.round σ θ)).toDiffeomorph,funext fun x => by
      rw [h.buffer_neg]
      exact (L.labels σ θ (zero_time T) x).2.2⟩
  exact (slice_transport_angles (h.buffer σ).neg_phase isOpen_univ h0
    fun θ _ => h.product_flow (h.isFlow σ θ)).2.2

/-- The transported graph chart in the coordinates of a frame. -/
def graphFrame (e : ∀ θ : Sphere, AngularBasis θ) (z : ℝ × FaceLabels × Sphere) : Space :=
  L.graph σ z.2.2 z.1
    (z.2.1.1,planeCoordinates (L.plane σ z.2.2) (planeVector (e z.2.2) z.2.1.2))

variable {O : Set Sphere} {e : ∀ θ : Sphere, AngularBasis θ}

theorem planeVector_contDiff {θ : Sphere} (a : AngularBasis θ) : ContDiff ℝ ∞ (planeVector a) :=
  ContDiff.sum fun i _ => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.smul contDiff_const

theorem planeCoordinates_contDiff {θ : Sphere} (a : AngularBasis θ) :
    ContDiff ℝ ∞ (planeCoordinates a) :=
  contDiff_euclidean.mpr fun _ => contDiff_const.inner ℝ contDiff_id

/-- The graph chart at time zero in a smooth frame is smooth jointly with the angle. -/
theorem root_angles (he : SmoothFrame O e) :
    SmoothAngles (Icc 0 S) O fun z : ℝ × FaceLabels × Sphere => graphFrame L σ e (0,z.2) := by
  let f : ℝ × Space × Sphere → Space := fun z =>
    join (T.v σ (0,z.2.1) z.2.2,planeCoordinates (e z.2.2) z.2.1)
  let g : ℝ × Space × Sphere → Space := fun z => graphFrame L σ e (0,join.symm z.2.1,z.2.2)
  have h1 : SmoothAngles (Icc 0 S) O fun z : ℝ × Space × Sphere => T.v σ (0,z.2.1) z.2.2 := by
    have h2 := ((h.buffer σ).neg_phase.smooth_angles O).freeze (zero_time T)
    rw [h.buffer_neg] at h2
    exact h2
  have hf : SmoothAngles (Icc 0 S) O f :=
    (h1.pair (smoothAngles_coordinates he (smoothAngles_space contDiff_id))).map
      (a := fun q : FaceLabels => join q) join.contDiff
  have hg : ∀ t ∈ Icc 0 S, ∀ θ ∈ O, Differentiable ℝ fun y => g (t,y,θ) := by
    intro t _ θ _
    have h3 : ContDiff ℝ ∞ fun w : FaceLabels =>
        ((w.1,planeCoordinates (L.plane σ θ) (planeVector (e θ) w.2)) : FaceLabels) :=
      contDiff_fst.prodMk ((planeCoordinates_contDiff _).comp
        ((planeVector_contDiff _).comp contDiff_snd))
    exact (((L.graph σ θ 0).contDiff.comp h3).comp join.symm.contDiff).differentiable (by simp)
  have hl (θ : Sphere) (q : FaceLabels) :
      (T.v σ (0,graphFrame L σ e (0,q,θ)) θ,planeCoordinates (e θ) (graphFrame L σ e (0,q,θ)))
        = q := by
    have h3 := L.graph_zero σ θ
      (q.1,planeCoordinates (L.plane σ θ) (planeVector (e θ) q.2))
    have h5 : T.v σ (0,graphFrame L σ e (0,q,θ)) θ = q.1 := congrArg Prod.fst h3
    refine Prod.ext h5 ?_
    have h4 : planeCoordinates (L.plane σ θ) (graphFrame L σ e (0,q,θ)) =
        planeCoordinates (L.plane σ θ) (planeVector (e θ) q.2) := congrArg Prod.snd h3
    change planeCoordinates (e θ) (graphFrame L σ e (0,q,θ)) = q.2
    rw [← planeCoordinates_project (e θ) (L.plane σ θ),h4,planeCoordinates_change,
      planeCoordinates_vector]
  have left : ∀ t ∈ Icc 0 S, ∀ θ ∈ O, ∀ x, g (t,f (t,x,θ),θ) = x := by
    intro t _ θ _ x
    change graphFrame L σ e (0,join.symm (join _),θ) = x
    rw [join.symm_apply_apply]
    change L.graph σ θ 0 (T.v σ (0,x) θ,planeCoordinates (L.plane σ θ)
      (planeVector (e θ) (planeCoordinates (e θ) x))) = x
    rw [planeCoordinates_project]
    have h3 := L.graph_symm σ θ 0 (zero_time T) x
    rw [h.back_zero] at h3
    change L.graph σ θ 0 (graphLabels T σ (L.plane σ θ) x) = x
    rw [← h3,(L.graph σ θ 0).apply_symm_apply]
  have right : ∀ t ∈ Icc 0 S, ∀ θ ∈ O, ∀ y, f (t,g (t,y,θ),θ) = y := by
    intro t _ θ _ y
    exact (congrArg (fun q : FaceLabels => join q) (hl θ (join.symm y))).trans
      (join.apply_symm_apply y)
  have h4 : SmoothAngles (Icc 0 S) O g := SmoothAngles.inverse he.isOpen hf hg left right
  refine (h4.substitute (smoothAngles_space (g := fun q : FaceLabels => join q)
    join.contDiff)).congr he.isOpen fun t _ q θ _ => ?_
  change graphFrame L σ e (0,q,θ) = graphFrame L σ e (0,join.symm (join q),θ)
  rw [join.symm_apply_apply]

/-- **Graph charts in smooth frames.** The plane labels of the transported graph chart and its
inverse are smooth in time, space and angle up to the caps, in every smooth frame. -/
theorem graph_angles (he : SmoothFrame O e) :
    SmoothAngles (Icc 0 S) O (fun z : ℝ × Space × Sphere => planeCoordinates (e z.2.2)
      (planeVector (L.plane σ z.2.2) ((L.graph σ z.2.2 z.1).symm z.2.1).2)) ∧
    SmoothAngles (Icc 0 S) O (graphFrame L σ e) := by
  obtain ⟨h1,h2⟩ := flow_angles L σ
  constructor
  · refine (smoothAngles_coordinates he (smoothAngles_mono h2 (subset_univ O))).congr he.isOpen
      fun t ht x θ _ => ?_
    change planeCoordinates (e θ) (planeVector (L.plane σ θ) ((L.graph σ θ t).symm x).2) =
      planeCoordinates (e θ) (h.back σ θ (t,x))
    rw [L.graph_symm σ θ t ht]
    exact planeCoordinates_project (e θ) (L.plane σ θ) _
  · exact ((smoothAngles_mono h1 (subset_univ O)).substitute (root_angles L σ he)).congr
      he.isOpen fun t ht q θ _ => (L.transported σ θ ht).1 _

end Curvature.Aggregation.PrefixHeat

namespace Curvature.Aggregation.PrefixData.Base

open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open TransportCap (Compared)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ}

/-- The slab metric satisfies `K⁻¹I₃ ≤ g_t ≤ K I₃` in the normal labels for every `K ≥ 2`. -/
theorem slab_compared (X : Base.{u} C μ ε) {K : ℝ} (hK : 2 ≤ K) : Compared X.T.slab K :=
  fun p hp w => by
    obtain ⟨h1,h2⟩ := X.uniform.comparison p.1 hp p.2 w
    have h3 : K⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hK
    exact ⟨(mul_le_mul_of_nonneg_right h3 (sq_nonneg _)).trans h1,
      h2.trans (mul_le_mul_of_nonneg_right hK (sq_nonneg _))⟩

end Curvature.Aggregation.PrefixData.Base
