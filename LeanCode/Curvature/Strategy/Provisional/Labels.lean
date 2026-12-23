import Curvature.Optical.NormalizedPhase.CutCharts.Coordinates
import Curvature.Strategy.Provisional.ScreenFrame

/-!
# Graph and angular labels of a prefix

Definition `st:fd152-2:labels`. For each sign and angle the graph chart `X^g_t(c,y)` is the inverse
of `x ↦ (v_σ(0,F_t⁻¹x),proj_{ω^⊥}F_t⁻¹x)` and the angular chart `X^a_t(c,z)` is the inverse of
`x ↦ (v_σ(t,x),d_ωv_σ(t,x))`, with the flow `F_t` of `nN` from time zero. The phase and its angular
differential are constant along the flow, so both charts are transported from time zero, are jointly
smooth up to the caps and lift `∂_t` to `nL`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal InnerProductSpace Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt planeAt_eq)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.NormalData (Event Sign Ψ)
open Optical.NormalizedPhase (AngularBasis join label label_fst)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S Λ : ℝ} {T : TransportedDatum S}

/-! ### The flow -/

namespace UniformDatum
variable (h : UniformDatum T Λ) (σ : Sign) (θ : Sphere)

/-- The spatial flow `F_t` of `nN` from time zero. -/
def flow : Event → Space := (h.exists_flow σ θ).choose

/-- The inverses `F_t⁻¹` of the flow maps. -/
def back : Event → Space := (h.exists_flow σ θ).choose_spec.choose

theorem isFlow : PrefixFlow (Icc 0 S) (rayVelocity T σ θ) (h.flow σ θ) (h.back σ θ) :=
  (h.exists_flow σ θ).choose_spec.choose_spec

theorem back_zero (x : Space) : h.back σ θ (0,x) = x := by
  have he := (h.isFlow σ θ).left 0 (zero_time T) x
  rwa [(h.isFlow σ θ).initial] at he

end UniformDatum

/-! ### The label maps -/

/-- The coordinates of the projection to `ω^⊥` in an orthonormal basis of `ω^⊥`. -/
def planeCoordinates {θ : Sphere} (a : AngularBasis θ) (x : Space) : R₂ :=
  WithLp.toLp 2 fun i => ⟪(a i : Space),x⟫_ℝ

/-- They are the coordinates of the orthogonal projection to the plane `ω^⊥`. -/
theorem planeCoordinates_eq {θ : Sphere} (a : AngularBasis θ) (x : Space) :
    planeCoordinates a x = a.repr ((planeAt θ).orthogonalProjectionOnto x) := by
  ext i
  rw [a.repr_apply_apply,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rfl

/-- The graph labels `x ↦ (v_σ(0,x),proj_{ω^⊥}x)` at time zero. -/
def graphLabels (T : TransportedDatum S) (σ : Sign) {θ : Sphere} (a : AngularBasis θ)
    (x : Space) : FaceLabels := (T.v σ (0,x) θ,planeCoordinates a x)

/-- The angular labels `x ↦ (v_σ(t,x),d_ωv_σ(t,x))`. An orthonormal basis of `T_ωS²` gives the round
orthonormal identification of the covectors with `ℝ²`. -/
def angularLabels (T : TransportedDatum S) (σ : Sign) {θ : Sphere} (a : AngularBasis θ)
    (p : Event) : FaceLabels :=
  (label a).symm (Ψ (fun q => T.v σ (q.1,q.2.1) q.2.2) p.1 θ p.2)

theorem angularLabels_fst (σ : Sign) {θ : Sphere} (a : AngularBasis θ) (p : Event) :
    (angularLabels T σ a p).1 = T.v σ p θ := by
  rw [← label_fst a,angularLabels,(label a).apply_symm_apply]
  rfl

/-- The angular labels are constant along the flow. -/
theorem angularLabels_back (h : UniformDatum T Λ) (σ : Sign) {θ : Sphere} (a : AngularBasis θ)
    {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) :
    angularLabels T σ a (t,x) = angularLabels T σ a (0,h.back σ θ (t,x)) := by
  have hl := h.labels_constant (h.isFlow σ θ) ht (h.back σ θ (t,x))
  rw [(h.isFlow σ θ).right t ht] at hl
  exact congrArg (label a).symm hl

/-! ### Families of diffeomorphisms -/

/-- A family of diffeomorphisms whose inverses are transported by the flow is a transported
chart. -/
def FaceChart.ofFamily {σ : Sign} {θ : Sphere} (h : UniformDatum T Λ) {F G : Event → Space}
    (hF : PrefixFlow (Icc 0 S) (rayVelocity T σ θ) F G) (g : ℝ → FaceLabels ≃ₘ[ℝ] Space)
    (hg : ∀ t ∈ Icc 0 S, ∀ x, (g t).symm x = (g 0).symm (G (t,x)))
    (he : ∀ q, T.v σ (0,g 0 q) θ = q.1) : FaceChart T σ θ :=
  have hX : ∀ t ∈ Icc 0 S, ∀ q, g t q = F (t,g 0 q) := fun t ht q => by
    have hq : (g t).symm (F (t,g 0 q)) = q := by
      rw [hg t ht,hF.left t ht,(g 0).symm_apply_apply]
    rw [← (g t).apply_symm_apply (F (t,g 0 q)),hq]
  let C := ofInitial h hF (g 0) he
  { X := fun p => g p.1 p.2
    inverse := fun p => (g p.1).symm p.2
    slices :=
      ⟨fun z hz => (C.slices.smooth z hz).congr (by
          filter_upwards [self_mem_nhdsWithin] with p hp using (hg p.1 hp.1 p.2).symm),
        fun z hz => (C.slices.inverse_smooth z hz).congr (by
          filter_upwards [self_mem_nhdsWithin] with p hp using (hX p.1 hp.1 p.2).symm),
        fun t _ x => (g t).apply_symm_apply x,fun t _ q => (g t).symm_apply_apply q⟩
    level := fun t ht q => by
      rw [hX t ht q]
      exact C.level t ht q
    velocity := fun q t ht => by
      rw [hX t ht q]
      exact (C.velocity q t ht).congr (fun s hs => hX s hs q) (hX t ht q) }

/-- The graph and angular charts at all signs, angles and times. The values outside `[0,S]` play no
role. The joint smoothness and the lift of `∂_t` to `nL` follow in `graphChart` and
`angularChart`. -/
structure LabelCharts (h : UniformDatum T Λ) where
  plane : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ
  round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ
  graph : Sign → Sphere → ℝ → FaceLabels ≃ₘ[ℝ] Space
  angular : Sign → Sphere → ℝ → FaceLabels ≃ₘ[ℝ] Space
  graph_symm : ∀ σ θ, ∀ t ∈ Icc 0 S, ∀ x,
    (graph σ θ t).symm x = graphLabels T σ (plane σ θ) (h.back σ θ (t,x))
  angular_symm : ∀ σ θ, ∀ t ∈ Icc 0 S, ∀ x,
    (angular σ θ t).symm x = angularLabels T σ (round σ θ) (t,x)

namespace LabelCharts

variable {h : UniformDatum T Λ}

/-- Diffeomorphisms at time zero determine the labels at all times. -/
def ofInitial (plane round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ)
    (g a : Sign → Sphere → FaceLabels ≃ₘ[ℝ] Space)
    (hg : ∀ σ θ x, (g σ θ).symm x = graphLabels T σ (plane σ θ) x)
    (ha : ∀ σ θ x, (a σ θ).symm x = angularLabels T σ (round σ θ) (0,x)) : LabelCharts h where
  plane := plane
  round := round
  graph σ θ t := open Classical in
    if ht : t ∈ Icc 0 S then (g σ θ).trans ((h.isFlow σ θ).diffeo ht) else g σ θ
  angular σ θ t := open Classical in
    if ht : t ∈ Icc 0 S then (a σ θ).trans ((h.isFlow σ θ).diffeo ht) else a σ θ
  graph_symm σ θ t ht x := by
    rw [dif_pos ht]
    exact hg σ θ _
  angular_symm σ θ t ht x := by
    rw [dif_pos ht,angularLabels_back h σ _ ht]
    exact ha σ θ _

variable (L : LabelCharts h) (σ : Sign) (θ : Sphere)

theorem graph_zero (q : FaceLabels) :
    graphLabels T σ (L.plane σ θ) (L.graph σ θ 0 q) = q := by
  have he := L.graph_symm σ θ 0 (zero_time T) (L.graph σ θ 0 q)
  rw [(L.graph σ θ 0).symm_apply_apply,h.back_zero] at he
  exact he.symm

theorem angular_labels {t : ℝ} (ht : t ∈ Icc 0 S) (q : FaceLabels) :
    angularLabels T σ (L.round σ θ) (t,L.angular σ θ t q) = q := by
  rw [← L.angular_symm σ θ t ht,(L.angular σ θ t).symm_apply_apply]

/-- The graph chart `X^g`, transported from time zero. -/
def graphChart : FaceChart T σ θ :=
  .ofFamily h (h.isFlow σ θ) (L.graph σ θ) (fun t ht x => by
    rw [L.graph_symm σ θ t ht,L.graph_symm σ θ 0 (zero_time T),h.back_zero])
    fun q => congrArg Prod.fst (L.graph_zero σ θ q)

/-- The angular chart `X^a`, transported from time zero. -/
def angularChart : FaceChart T σ θ :=
  .ofFamily h (h.isFlow σ θ) (L.angular σ θ) (fun t ht x => by
    rw [L.angular_symm σ θ t ht,L.angular_symm σ θ 0 (zero_time T),angularLabels_back h σ _ ht])
    fun q => (angularLabels_fst σ (L.round σ θ) _).symm.trans
      (congrArg Prod.fst (L.angular_labels σ θ (zero_time T) q))

theorem graphChart_X (p : ℝ × FaceLabels) :
    (L.graphChart σ θ).X p = L.graph σ θ p.1 p.2 := rfl

theorem angularChart_X (p : ℝ × FaceLabels) :
    (L.angularChart σ θ).X p = L.angular σ θ p.1 p.2 := rfl

theorem graphChart_inverse (p : Event) :
    (L.graphChart σ θ).inverse p = (L.graph σ θ p.1).symm p.2 := rfl

theorem angularChart_inverse (p : Event) :
    (L.angularChart σ θ).inverse p = (L.angular σ θ p.1).symm p.2 := rfl

/-- The transition `(X^a_t)⁻¹ ∘ X^g_t` from graph to angular labels. -/
def transition (t : ℝ) : FaceLabels ≃ₘ[ℝ] FaceLabels :=
  (L.graph σ θ t).trans (L.angular σ θ t).symm

end LabelCharts

/-! ### Labels with orientation and comparison -/

/-- The full pull-back metric lies between `D⁻¹I₃` and `DI₃` in the Euclidean labels. -/
def FaceChart.Comparison {σ : Sign} {θ : Sphere} (C : FaceChart T σ θ) (D : ℝ) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ q w : FaceLabels, D⁻¹ * (w.1^2 + ‖w.2‖^2) ≤ C.metric (t,q) w w ∧
    C.metric (t,q) w w ≤ D * (w.1^2 + ‖w.2‖^2)

/-- **Definition** `st:fd152-2:labels`. The graph and angular charts of a prefix, where the graph
basis is oriented so that `γ_g(0)^{-1/2}∂_y` is positive in the screen orientation. -/
structure PrefixLabels (h : UniformDatum T Λ) (o : T.slab.Oriented) extends LabelCharts h where
  positive : ∀ σ θ, (toLabelCharts.graphChart σ θ).Positive o

namespace PrefixLabels

variable {h : UniformDatum T Λ} {o : T.slab.Oriented} (L : PrefixLabels h o)

/-- The comparison `D` of the labels. It bounds both full pull-back metrics, and the differentials
of `(X^a_t)⁻¹X^g_t` and its inverse in the Euclidean labels. -/
structure Comparison (D : ℝ) : Prop where
  one : 1 ≤ D
  graph : ∀ σ θ, (L.graphChart σ θ).Comparison D
  angular : ∀ σ θ, (L.angularChart σ θ).Comparison D
  transition : ∀ σ θ, ∀ t ∈ Icc 0 S, ∀ q w : FaceLabels,
    ‖join (fderiv ℝ (L.transition σ θ t) q w)‖ ≤ D * ‖join w‖
  transition_symm : ∀ σ θ, ∀ t ∈ Icc 0 S, ∀ q w : FaceLabels,
    ‖join (fderiv ℝ (L.transition σ θ t).symm q w)‖ ≤ D * ‖join w‖

variable (σ : Sign) (θ : Sphere) (c : ℝ) (m : Event → ℝ)

/-- The norm `S_g(F)` on the face of level c of a field with magnitude m, the `L²(dy)` norm of the
pointwise time maximum over `[0,S]`. -/
def graphMax : ℝ≥0∞ := (L.graphChart σ θ).maxNorm c S m

/-- The norm `S_a(F)`, the `L²(dz)` norm of the pointwise time maximum. -/
def angularMax : ℝ≥0∞ := (L.angularChart σ θ).maxNorm c S m

end PrefixLabels

/-- The labels of prefix inputs with normal comparison `Λ`, in the orientation of the adapted
spacetime frame. -/
abbrev Inputs.Labels {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} {d : ℝ} {P : Choices p} {D : CutoffInput p}
    {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes} (I : Inputs P D hs S d z)
    (hc : Compared I.toFramed Λ) := PrefixLabels (I.uniformDatum hc) I.orientation

end Curvature.Strategy.Provisional
