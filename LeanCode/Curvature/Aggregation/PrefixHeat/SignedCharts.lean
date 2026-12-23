import Curvature.Aggregation.PrefixData.Initial
import Curvature.Aggregation.PrefixHeat.AngularGraph
import Curvature.TransportCap.Physical

/-!
# The signed section charts of a prefix

For Lemma `st:fd147-3:cut-heat`, step 1. The section charts `(v,y)` of the increasing branch `u_-`
are the transported graph charts of `v_- = -u_-` at the level `-v`. The flip of the level is an
isometry of the labels, so the comparison of the metrics is unchanged, and the charts move with
`nL`. They are smooth jointly with the angle. A chart depends only on the values of the phase on
the closed slab, so the same maps serve both increasing branches.
-/

open Filter Set Module Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff InnerProductSpace Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072

universe u

namespace Curvature.Aggregation.PrefixHeat

open Angular (Space Sphere planeAt)
open Dispersive.Rays (TransportedDatum)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign minus)
open Optical.NormalizedPhase (AngularBasis SmoothAngles SmoothFrame exists_smoothFrame)
open Parabolic (spatialDeriv)
open Strategy.Provisional
open TransportCap (Plane RayChart)

/-! ### Phases with the same values on the slab -/

section Congruence
variable {J : Time.Domain} {D : NormalSlab J Space Space} {v v' : Event → ℝ} {K : ℝ}

/-- A transported chart depends only on the values of the phase on the slab. -/
def rayCongr (a : RayChart D v K) (h : ∀ q : Event, q.1 ∈ J.carrier → v' q = v q) :
    RayChart D v' K where
  y := a.y
  x := a.x
  smooth_y := a.smooth_y
  smooth_x := a.smooth_x
  left t ht q := by rw [h (t,q) ht]; exact a.left t ht q
  level t ht z := (h _ ht).trans (a.level t ht z)
  right := a.right
  label := a.label
  face := a.face
  ray z t ht := by
    have e : D.grad (t,a.x t z) v' = D.grad (t,a.x t z) v :=
      congrArg (fun f => gradient 𝓘(ℝ,Space) (D.h t) f (a.x t z)) (funext fun x => h (t,x) ht)
    have e' : TransportCap.direction D v' (t,a.x t z) = TransportCap.direction D v (t,a.x t z) := by
      rw [TransportCap.direction,TransportCap.direction,e]
    rw [e']
    exact a.ray z t ht

/-- The transported charts of one phase are charts of every phase with the same values on the
slab. -/
def chartsCongr {P Q : SpherePhase D} (c : TransportedCharts P K)
    (h : ∀ θ, ∀ q : Event, q.1 ∈ J.carrier → Q.phase θ q = P.phase θ q) :
    TransportedCharts Q K where
  chart θ := rayCongr (c.chart θ) (h θ)
  basis := c.basis
  smooth := c.smooth
  smooth_inverse := c.smooth_inverse

end Congruence

/-- The transport direction `-b∇u` of a phase at a fixed angle is its unit normal. -/
theorem direction_normal {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D)
    {p : Event} (hp : p.1 ∈ J.carrier) (θ : Sphere) :
    TransportCap.direction D (P.phase θ) p = PhaseSlab.normal P p θ :=
  congrArg (fun r : ℝ => -(r • P.gradU p θ)) (TransportCap.lapse_phase P hp (mem_univ θ))

/-! ### The charts at the flipped level -/

/-- The flip `(v,y) ↦ (-v,y)` of the level. -/
def levelFlip : FaceLabels ≃L[ℝ] FaceLabels :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (.refl ℝ _)

theorem levelFlip_apply (z : FaceLabels) : levelFlip z = (-z.1,z.2) := rfl

variable {S Λ K : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} (L : LabelCharts h)

/-- The derivative of the flipped chart is the one of the graph chart at the flipped vector. -/
theorem flipped_deriv (θ : Sphere) (t : ℝ) (z w : FaceLabels) :
    fderiv ℝ (fun z => L.graph minus θ t (levelFlip z)) z w =
      spatialDeriv (L.graphChart minus θ).X (t,levelFlip z) (levelFlip w) := by
  have h1 : HasFDerivAt (fun z => L.graph minus θ t (levelFlip z))
      ((fderiv ℝ (L.graph minus θ t) (levelFlip z)).comp (levelFlip : FaceLabels →L[ℝ] _)) z :=
    (((L.graph minus θ t).contDiff.differentiable (by simp)) (levelFlip z)).hasFDerivAt.comp z
      levelFlip.hasFDerivAt
  rw [h1.fderiv]
  rfl

/-- The section chart `(v,y)` of `u_- = -v_-` at one angle. -/
def minusRay (θ : Sphere) (H : (L.graphChart minus θ).Comparison K) :
    RayChart T.slab ((increasing T minus).phase θ) K where
  y t x := ((L.graph minus θ t).symm x).2
  x t z := L.graph minus θ t (levelFlip z)
  smooth_y t _ := contDiff_snd.comp (L.graph minus θ t).symm.contDiff
  smooth_x t _ := (L.graph minus θ t).contDiff.comp levelFlip.contDiff
  left t ht q := by
    have h1 := (L.labels minus θ ht q).1
    have h2 : (increasing T minus).phase θ (t,q) = T.u minus (t,q,θ) := increasing_minus T _
    have h3 : T.v minus (t,q) θ = -T.u minus (t,q,θ) := neg_one_mul _
    change L.graph minus θ t (-((increasing T minus).phase θ (t,q)),
      ((L.graph minus θ t).symm q).2) = q
    rw [h2,← h3,← h1]
    exact (L.graph minus θ t).apply_symm_apply q
  level t ht z := by
    have h1 := (L.graphChart minus θ).level t ht (levelFlip z)
    have h2 : (increasing T minus).phase θ (t,L.graph minus θ t (levelFlip z)) =
      T.u minus (t,L.graph minus θ t (levelFlip z),θ) := increasing_minus T _
    have h3 : T.v minus (t,L.graph minus θ t (levelFlip z)) θ =
      -T.u minus (t,L.graph minus θ t (levelFlip z),θ) := neg_one_mul _
    rw [h2]
    exact neg_injective (h3.symm.trans h1)
  right t _ z := (congrArg Prod.snd ((L.graph minus θ t).symm_apply_apply (levelFlip z)) :
    ((L.graph minus θ t).symm (L.graph minus θ t (levelFlip z))).2 = (levelFlip z).2)
  label t ht z w := by
    have h1 := H t ht (levelFlip z) (levelFlip w)
    rw [FaceChart.metric_apply,← flipped_deriv,levelFlip_apply w,neg_sq] at h1
    exact h1
  face s := (L.graphChart minus θ).smooth.smooth.comp
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd) :
      ContDiff ℝ ∞ fun p : ℝ × Plane => ((p.1,(-s,p.2)) : ℝ × FaceLabels)).contDiffOn
        fun _ hp => ⟨hp.1,mem_univ _⟩
  ray z t ht := by
    have h1 : (increasing T minus).phase θ = (T.phase minus).phase θ := by
      rw [increasing_phase,Initial.SignedChart.argument_minus,neg_neg]
    rw [h1,direction_normal (T.phase minus) (p := (t,L.graph minus θ t (levelFlip z))) ht θ]
    refine ((L.graphChart minus θ).velocity (levelFlip z) t ht).congr_deriv ?_
    exact congrArg (T.slab.n (t,L.graph minus θ t (levelFlip z)) • ·)
      (congrArg Prod.snd (T.phase_N (σ := minus) (θ := θ)
        (p := (t,L.graph minus θ t (levelFlip z))) ht)).symm

/-- The plane labels of the section charts and the inverse charts, in the coordinates of a frame,
are those of the transported graph at the flipped level. -/
theorem minusRay_frames (H : ∀ θ, (L.graphChart minus θ).Comparison K)
    (e : ∀ θ : Sphere, AngularBasis θ) :
    frameLabels (fun θ => minusRay L θ (H θ)) (L.plane minus) e = (fun z =>
      planeCoordinates (e z.2.2) (planeVector (L.plane minus z.2.2)
        ((L.graph minus z.2.2 z.1).symm z.2.1).2)) ∧
    frameInverse (fun θ => minusRay L θ (H θ)) (L.plane minus) e =
      fun z => graphFrame L minus e (z.1,levelFlip z.2.1,z.2.2) := ⟨rfl,rfl⟩

/-- **The transported section charts of `u_-`.** They are the transported graphs at the flipped
level, in the projection bases of the graph charts, and are smooth jointly with the angle. -/
def minusCharts (H : ∀ θ, (L.graphChart minus θ).Comparison K) :
    TransportedCharts (increasing T minus) K :=
  .ofFrames (fun θ => minusRay L θ (H θ)) (L.plane minus) fun θ₀ => by
    obtain ⟨O,e,hO,he⟩ := exists_smoothFrame θ₀
    obtain ⟨h1,h2⟩ := graph_angles L minus he
    refine ⟨O,e,hO,he,?_,?_⟩
    · rw [(minusRay_frames L H e).1]
      exact h1
    · rw [(minusRay_frames L H e).2]
      exact h2.substitute (smoothAngles_space levelFlip.contDiff)

end Curvature.Aggregation.PrefixHeat

namespace Curvature.Aggregation.PrefixData.Base

open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical.NormalData (Event Sign minus)
open Strategy.Provisional

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ} (X : Base.{u} C μ ε) {Λ K : ℝ}
    {h : UniformDatum X.T Λ} (L : LabelCharts h)

/-- The section charts of both increasing branches. The branches agree on the closed slab, so both
have the transported graphs of `v_-` at the flipped level. -/
def signedCharts (H : ∀ θ, (L.graphChart minus θ).Comparison K) (σ : Sign) :
    TransportedCharts (increasing X.T σ) K :=
  PrefixHeat.chartsCongr (PrefixHeat.minusCharts L H) fun θ _ hq =>
    (X.increasing_eq σ hq θ).trans (X.increasing_eq minus hq θ).symm

/-- The charts have the projection bases and the graphs of the labels, for both branches. -/
theorem signedCharts_spec (H : ∀ θ, (L.graphChart minus θ).Comparison K) (σ : Sign) :
    (∀ θ, (X.signedCharts L H σ).basis θ = L.plane minus θ) ∧
    (∀ θ t z, ((X.signedCharts L H σ).chart θ).x t z = L.graph minus θ t (-z.1,z.2)) ∧
    ∀ θ t x, ((X.signedCharts L H σ).chart θ).y t x = ((L.graph minus θ t).symm x).2 :=
  ⟨fun _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

end Curvature.Aggregation.PrefixData.Base
