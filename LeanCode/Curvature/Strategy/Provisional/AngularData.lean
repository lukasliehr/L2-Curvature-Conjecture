import Curvature.Optical.SignedFaces.Chart
import Curvature.Strategy.Provisional.Normal
import Curvature.Strategy.Provisional.NullCharts

/-!
# Uniform angular charts of a prefix

Definition `st:fd152-2:angular-data`. For both signs and all angles `A_t = (v_σ,d_ωv_σ)(t,·,ω)` is a
diffeomorphism of the slices, transported by nL, with comparison two. The record asks for full
transported charts whose inverse is `A_t` in the labels of a round basis. The spatial and the null
charts of `st:short-null:setting` and the signed faces of the product follow from it.
-/

open Filter Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Dispersive (angularD Target)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.Lapse (Framed slab)
open Optical.NormalData (ChartBounds Event Sign plus minus)
open Optical.NormalizedPhase (AngularBasis)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Optical.ShortNull (Strip)

set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A₀" => Optical.NormalizedPhase.Interval.model

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {S d Λ K₀ : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes}

/-- The plus seed `a = u_+(0)`. -/
def Inputs.plusSeed (I : Inputs P D hs S d z) : NormalData.Seed := fun q =>
  I.phases.u plus (0,q.1,q.2)

/-- **Definition** `st:fd152-2:angular-data`. The angular record of prefix inputs with the seed
constant `K₀`. The chart C of `charts` has the inverse `A_t` in the labels of the round basis a, and
its velocity is `nV`, so that `∂_t` lifts to `nL`. In `fixed` the Gram form is
`G = g(d_ωN,d_ωN)`, see `angularGram`. The bound of the Hessian may depend on the inputs. -/
structure AngularRecord (I : Inputs P D hs S d z) (K₀ : ℝ) : Prop where
  one_le : 1 ≤ K₀
  reflection : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ : Sphere,
    I.transported.v plus q θ = I.transported.v minus q (-θ)
  charts : ∀ (σ : Sign) (θ : Sphere) (a : AngularBasis θ), ∃ C : FaceChart I.transported σ θ,
    (∀ t ∈ Icc 0 S, ∀ x, C.inverse (t,x) = angularLabels I.transported σ a (t,x)) ∧ C.Comparison 2
  fixed : ∀ σ : Sign, I.phases.Fixed σ 2
  gradient : ∀ θ x, ‖Dx I.plusSeed θ x‖ ∈ Icc (3/4 : ℝ) (5/4)
  hessian : ∃ K : ℝ, ∀ θ x, ‖Dxx I.plusSeed θ x‖ ≤ K
  seed : ChartBounds I.plusSeed K₀

namespace AngularRecord

variable {I : Inputs P D hs S d z}

/-- With the lapse bounds of the inputs the fixed signed phase data follow from the charts and the
pointwise bounds of b, `d_ωb` and G. -/
theorem of_comparison (h₁ : 1 ≤ K₀)
    (hr : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ : Sphere,
      I.transported.v plus q θ = I.transported.v minus q (-θ))
    (hc : ∀ (σ : Sign) (θ : Sphere) (a : AngularBasis θ), ∃ C : FaceChart I.transported σ θ,
      (∀ t ∈ Icc 0 S, ∀ x, C.inverse (t,x) = angularLabels I.transported σ a (t,x)) ∧
        C.Comparison 2)
    (hb : ∀ σ : Sign, AngularComparison I.transported σ 2)
    (hg : ∀ θ x, ‖Dx I.plusSeed θ x‖ ∈ Icc (3/4 : ℝ) (5/4))
    (hh : ∃ K : ℝ, ∀ θ x, ‖Dxx I.plusSeed θ x‖ ≤ K) (ha : ChartBounds I.plusSeed K₀) :
    AngularRecord I K₀ where
  one_le := h₁
  reflection := hr
  charts := hc
  fixed σ := (I.phases.fixed_iff σ I.time I.vacuum I.maximal fun _ hy => I.lapse_mem hy).mpr
    ⟨fun r θ => by
      obtain ⟨C,hC,-⟩ := hc σ θ (PhaseSlab.planeBasis θ)
      exact I.phases.charts_of_labels σ I.time I.vacuum I.maximal (PhaseSlab.planeBasis θ)
        (C.slice r.property).symm fun x => hC r.val r.property x,hb σ⟩
  gradient := hg
  hessian := hh
  seed := ha

variable (R : AngularRecord I K₀)
include R

/-- The bounds `1/2 ≤ b ≤ 2`, `|d_ωb| ≤ 2` and `|ζ|²/2 ≤ G(ζ,ζ) ≤ 2|ζ|²` on the closed slab. -/
theorem comparison (σ : Sign) : AngularComparison I.transported σ 2 :=
  ((I.phases.fixed_iff σ I.time I.vacuum I.maximal fun _ hy => I.lapse_mem hy).mp (R.fixed σ)).2

theorem mono {K₁ : ℝ} (h : K₀ ≤ K₁) : AngularRecord I K₁ :=
  { R with
    one_le := R.one_le.trans h
    seed := fun w => by
      obtain ⟨e,he,h₁,h₂⟩ := R.seed w
      exact ⟨e,he,fun x => (h₁ x).trans h,fun x => (h₂ x).trans h⟩ }

omit R in
/-- The full transported chart of the angular labels in the round basis a. -/
def chart (R : AngularRecord I K₀) (σ : Sign) {θ : Sphere} (a : AngularBasis θ) :
    FaceChart I.transported σ θ := (R.charts σ θ a).choose

theorem chart_inverse (σ : Sign) {θ : Sphere} (a : AngularBasis θ) {t : ℝ} (ht : t ∈ Icc 0 S)
    (x : Space) : (R.chart σ a).inverse (t,x) = angularLabels I.transported σ a (t,x) :=
  (R.charts σ θ a).choose_spec.1 t ht x

theorem chart_comparison (σ : Sign) {θ : Sphere} (a : AngularBasis θ) :
    (R.chart σ a).Comparison 2 := (R.charts σ θ a).choose_spec.2

/-- Any chart with the angular labels has comparison two. -/
theorem comparison_of_labels {σ : Sign} {θ : Sphere} {a : AngularBasis θ}
    {C : FaceChart I.transported σ θ}
    (h : ∀ t ∈ Icc 0 S, ∀ x, C.inverse (t,x) = angularLabels I.transported σ a (t,x)) :
    C.Comparison 2 :=
  FaceChart.comparison_congr (fun t ht x => (R.chart_inverse σ a ht x).trans (h t ht x).symm)
    (R.chart_comparison σ a)

/-- **The spatial and null charts of the record** in the sense of `st:short-null:setting`. In the
labels of any round basis the inverse `X_t` of `A_t` is a leaf chart of constant two for `v_σ` on
every closed slice, and `(t,y) ↦ (t,X_t(c,y))` is the transported chart of constant two of the short
null slab `{v_σ = c}` over `[0,S]` with the generator `T + V`. -/
theorem short_null (σ : Sign) (θ : Sphere) (a : AngularBasis θ) :
    ∃ C : FaceChart I.transported σ θ,
      (∀ t ∈ Icc 0 S, ∀ x, C.inverse (t,x) = angularLabels I.transported σ a (t,x)) ∧
      (∀ t ∈ Icc 0 S, ∃ Φ : ShortNull.LeafChart 𝓘(ℝ,Space) (I.transported.slab.h t)
        (fun x => I.transported.v σ (t,x) θ) 2, ∀ q, Φ.map q = C.X (t,q)) ∧
      ∀ v : ℝ, ∃ N : ShortNull.Slab A₀ I.field (cutClock I.times) 0 S 2,
        N.carrier = {q | I.transported.v σ (incl q) θ = v} ∧
        (∀ q, dι q (N.L q) = I.T (incl q) + (0,I.transported.V σ (incl q) θ)) ∧
        ∀ q ∈ Strip 0 S, incl (N.Ψ q) = (q.1,C.X (q.1,(v,q.2))) :=
  ⟨R.chart σ a,fun _ ht x => R.chart_inverse σ a ht x,
    fun _ ht => ⟨(R.chart σ a).leafChart one_le_two (R.chart_comparison σ a) ht,fun _ => rfl⟩,
    fun v => ⟨(R.chart σ a).nullSlab v I.lapse one_le_two (R.chart_comparison σ a),rfl,
      (R.chart σ a).nullSlab_generator v I.lapse one_le_two (R.chart_comparison σ a),
      fun _ hq => (R.chart σ a).nullSlab_chart v I.lapse one_le_two (R.chart_comparison σ a) hq⟩⟩

omit R in
/-- **The signed faces** (`st:fd149-2:faces`) of the uniform product of the inputs. -/
def signedFaces (R : AngularRecord I K₀) (hc : Compared I.toFramed Λ) :
    SignedFaces (I.uniform hc) where
  u σ := I.phases.joint σ
  phase σ := I.phases.strichartz σ
  charts σ r θ := ((R.fixed σ).smul σ.property).charts r θ
  null_lapse σ q θ := by
    have h := ((R.fixed σ).smul σ.property).null_lapse q θ
    rwa [← one_div] at h
  angular σ q θ := ((R.fixed σ).smul σ.property).angular q θ
  gram σ q θ ζ := by
    have h := ((R.fixed σ).smul σ.property).gram q θ ζ
    rwa [← one_div] at h

theorem signedFaces_U (hc : Compared I.toFramed Λ) (σ : Sign) (q : I.times × Space) (θ : Sphere) :
    (R.signedFaces hc).U σ (q,θ) = I.transported.v σ (incl q) θ := rfl

omit R in
/-- A full chart with comparison K gives the charts of the signed faces at every level. -/
def signedChart (R : AngularRecord I K₀) (hc : Compared I.toFramed Λ) {σ : Sign} {θ : Sphere}
    (C : FaceChart I.transported σ θ) {K : ℝ} (hK : 1 ≤ K) (hC : C.Comparison K) (v : ℝ) :
    SignedFaces.FaceChart (R.signedFaces hc) σ θ v K where
  one_le := hK
  Φ := C.point v
  embedding := C.point_embedding v
  image := C.point_image v
  extension _ hq _ hb := C.point_extension v hq hb
  over_time _ hq := congrArg Prod.fst (C.incl_point v hq)
  velocity _ hq := C.point_velocity v hq
  bounds := (C.nullSlab v I.lapse hK hC).bounds

end AngularRecord

end Curvature.Strategy.Provisional
