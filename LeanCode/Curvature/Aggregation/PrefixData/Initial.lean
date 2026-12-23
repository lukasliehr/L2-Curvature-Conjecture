import Curvature.Aggregation.PrefixData.Optical
import Curvature.Aggregation.SignedPrefix.Charts
import Curvature.Optical.NormalizedPhase.Unique
import Curvature.Optical.PhaseSlab.SecondForm

/-!
# Sizes, branches and initial normalization

Lemma `st:fd147-3:initial`. The phases `-u_-(·,ω)` and `u_+(·,-ω)` are normalized on one product and
have the same cap values, so they agree by uniqueness at two fixed angles. The fields of a phase on
the closed slab depend only on its values there. Hence the two increasing branches have the same
first order data, projected derivatives, sections and areas at the same `(t,v,ω)`.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology
noncomputable section

universe u

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign plus minus)
open Optical.PhaseSlab (carrier_measurable sectionArea)
open Slab (side)
open Strategy.Provisional

/-! ### Phases with the same values on the slab -/

section Agreement
variable {J : Time.Domain} {D : NormalSlab J Space Space} {P Q : SpherePhase D} {θ ν : Sphere}
    (h : ∀ q : Event, q.1 ∈ J.carrier → P.phase θ q = Q.phase ν q) {p : Event}

private theorem cov_side {Y Z : Event → Event} (hY : EqOn Y Z (side J.carrier Space))
    (hp : p.1 ∈ J.carrier) : D.cov p Y = D.cov p Z := by
  have hs : p ∈ side J.carrier Space := ⟨hp,mem_univ _⟩
  rw [NormalSlab.cov,NormalSlab.cov,NormalSlab.covIn,NormalSlab.covIn,rep_space,rep_space]
  exact congrArg₂ (fun A y => A + (D.ΓIn (chartAt Space p.2) p).flip y)
    (fderivWithin_congr hY (hY hs)) (hY hs)

include h

/-- The gradient, the null lapse and the vectors `N`, `L`, `L̲` agree on the slab. -/
theorem agree_fields (hp : p.1 ∈ J.carrier) : P.gradU p θ = Q.gradU p ν ∧ P.b p θ = Q.b p ν ∧
    P.N p θ = Q.N p ν ∧ P.L p θ = Q.L p ν ∧ P.B p θ = Q.B p ν := by
  have h₁ : P.gradU p θ = Q.gradU p ν :=
    congrArg (fun f => gradient 𝓘(ℝ,Space) (D.h p.1) f p.2) (funext fun x => h (p.1,x) hp)
  have h₂ : P.b p θ = Q.b p ν := congrArg (fun r => ((D.n p)⁻¹ * r)⁻¹)
    (derivWithin_congr (fun s hs => h (s,p.2) hs) (h p hp))
  have h₃ : P.N p θ = Q.N p ν := by rw [PositivePhase.N,PositivePhase.N,h₁,h₂]
  exact ⟨h₁,h₂,h₃,congrArg (D.T p + ·) h₃,congrArg (D.T p - ·) h₃⟩

/-- The first order data agree. All coefficients of the phase are functions of them. -/
theorem agree_jet (hp : p.1 ∈ J.carrier) : P.jet p θ = Q.jet p ν := by
  have hs : p ∈ side J.carrier Space := ⟨hp,mem_univ _⟩
  have h₁ : D.cov p (fun q => P.L q θ) = D.cov p (fun q => Q.L q ν) :=
    cov_side (fun q hq => (agree_fields h hq.1).2.2.2.1) hp
  have hb : EqOn (P.logb θ) (Q.logb ν) (side J.carrier Space) :=
    fun q hq => congrArg Real.log (agree_fields h hq.1).2.1
  have h₂ : diff (E := Space) J (P.logb θ) p = diff (E := Space) J (Q.logb ν) p :=
    fderivWithin_congr hb (hb hs)
  rw [PositivePhase.jet,PositivePhase.jet,h₁,h₂,(agree_fields h hp).2.2.1]
  rfl

/-- Projected covariant derivatives of tensors with the same values on the slab agree. -/
theorem agree_DP {r : ℕ} {F G : Event → Event [×r]→L[ℝ] ℝ}
    (hF : ∀ q : Event, q.1 ∈ J.carrier → F q = G q) (hp : p.1 ∈ J.carrier) :
    P.DP θ F p = Q.DP ν G p := by
  have hj (q : Event) (hq : q.1 ∈ J.carrier) : P.proj q θ = Q.proj q ν :=
    congrArg Jet.proj (agree_jet h hq)
  have hc : D.covT p (fun q => pull (P.proj q θ) (F q)) =
      D.covT p fun q => pull (Q.proj q ν) (G q) :=
    NormalSlab.covT_congr D (fun q hq => by rw [hj q hq,hF q hq]) hp
  funext X
  rw [PositivePhase.DP,PositivePhase.DP,hj p hp,hc]

/-- The sections of the same level have the same area. -/
theorem agree_area {t : ℝ} (ht : t ∈ J.carrier) (s : ℝ) :
    sectionArea P t s θ = sectionArea Q t s ν := by
  have key : ∀ (f g : Space → ℝ) (hf : Coarea.RegularLevel (D.h t) univ f)
      (hg : Coarea.RegularLevel (D.h t) univ g), f = g →
        (hf.area s).map Subtype.val = (hg.area s).map Subtype.val := by
    rintro f _ hf hg rfl
    rfl
  rw [PhaseSlab.sectionArea_eq P ht (mem_univ _),PhaseSlab.sectionArea_eq Q ht (mem_univ _)]
  exact key _ _ _ _ (funext fun x => h (t,x) ht)

/-- The measures `dt dA_t` on the faces of the same level agree. -/
theorem agree_face (s : ℝ) : PhaseSlab.face P s θ = PhaseSlab.face Q s ν := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [PhaseSlab.lintegral_face P hf,PhaseSlab.lintegral_face Q hf]
  exact setLIntegral_congr_fun (carrier_measurable J) fun t ht => by rw [agree_area h ht]

end Agreement

/-! ### The two branches -/

/-- Uniqueness of normalized phases at the angles `ω` and `-ω` extends the relation of the cap
values to the closed slab. -/
theorem phase_reflection {S Λ : ℝ} {T : TransportedDatum S} (h : UniformDatum T Λ)
    (h₀ : ∀ (x : Space) (θ : Sphere), T.u minus (0,x,θ) = -T.u plus (0,x,-θ)) {t : ℝ}
    (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) :
    T.u minus (t,x,θ) = -T.u plus (t,x,-θ) := by
  have h₁ (q : Event) (θ : Sphere) : T.v minus q θ = -T.u minus (q.1,q.2,θ) := neg_one_mul _
  have h₂ (q : Event) (θ : Sphere) : T.v plus q θ = T.u plus (q.1,q.2,θ) := one_mul _
  have h₃ : NormalizedPhase.Phase (h.buffer minus).product (h.buffer plus).neg :=
    (h.buffer plus).neg_phase
  have e := NormalizedPhase.Phase.unique_at (h.buffer minus).neg_phase h₃ θ (-θ) (fun x => by
    rw [h.buffer_neg,h.buffer_neg]
    change T.v minus (0,x) θ = T.v plus (0,x) (-θ)
    rw [h₁,h₂,h₀ x θ,neg_neg]) (p := (t,x)) ⟨ht,mem_univ _⟩
  rw [h.buffer_neg,h.buffer_neg] at e
  change T.v minus (t,x) θ = T.v plus (t,x) (-θ) at e
  rw [h₁,h₂] at e
  exact neg_eq_iff_eq_neg.mp e

namespace Base

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ} (X : Base.{u} C μ ε)

/-- **Lemma** `st:fd147-3:initial`. The sizes `0 ≤ a ≤ 2d_b ≤ ε ≤ m ≤ η` and `16m ≤ η`, and
`u_-(t,x,ω) = -u_+(t,x,-ω)` on the closed slab. The common normalization `x = X/4` and the cap seed
are in `cap` and `caps`. -/
theorem initial : (0 ≤ X.record.capSize ∧ X.record.capSize ≤ 2 * X.record.buffer ∧
      2 * X.record.buffer ≤ ε ∧ ε ≤ X.record.q.m ∧ X.record.q.m ≤ X.record.q.η ∧
      16 * X.record.q.m ≤ X.record.q.η) ∧
    ∀ t ∈ Icc 0 X.S, ∀ (x : Space) (θ : Sphere),
      X.T.u minus (t,x,θ) = -X.T.u plus (t,x,-θ) := by
  have h := X.record.sizes
  refine ⟨⟨X.record.capSize_le.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2⟩,
    fun t ht x θ => phase_reflection X.uniform (fun x θ => ?_) ht x θ⟩
  rw [(X.caps x θ).1,(X.caps x (-θ)).2.1,neg_neg,neg_neg]

/-- Both increasing branches `u_-(t,x,ω)` and `-u_+(t,x,-ω)` are the phase `u_-`. -/
theorem increasing_eq (σ : Sign) {q : Event} (hq : q.1 ∈ Icc 0 X.S) (θ : Sphere) :
    (increasing X.T σ).phase θ q = X.T.u minus (q.1,q.2,θ) := by
  rcases Optical.NormalData.signs σ with rfl | rfl
  · exact (increasing_plus X.T _).trans (X.initial.2 q.1 hq q.2 θ).symm
  · exact increasing_minus X.T _

/-- The two increasing branches agree with their tensors and sections at the same `(t,v,ω)`. The
first order data agree as functions of the angle, so their angular derivatives agree as well. -/
theorem branches :
    (∀ q : Event, q.1 ∈ Icc 0 X.S → (increasing X.T plus).jet q = (increasing X.T minus).jet q) ∧
    (∀ {r : ℕ} {F G : Event → Event [×r]→L[ℝ] ℝ}, (∀ q : Event, q.1 ∈ Icc 0 X.S → F q = G q) →
      ∀ q : Event, q.1 ∈ Icc 0 X.S → ∀ θ,
        (increasing X.T plus).DP θ F q = (increasing X.T minus).DP θ G q) ∧
    (∀ t ∈ Icc 0 X.S, ∀ s θ, {x | (increasing X.T plus).u (t,x,θ) = s} =
        {x | (increasing X.T minus).u (t,x,θ) = s} ∧
      sectionArea (increasing X.T plus) t s θ = sectionArea (increasing X.T minus) t s θ) ∧
    ∀ s θ, PhaseSlab.face (increasing X.T plus) s θ =
      PhaseSlab.face (increasing X.T minus) s θ := by
  have h (θ : Sphere) (q : Event) (hq : q.1 ∈ Icc 0 X.S) :
      (increasing X.T plus).phase θ q = (increasing X.T minus).phase θ q :=
    (X.increasing_eq plus hq θ).trans (X.increasing_eq minus hq θ).symm
  exact ⟨fun q hq => funext fun θ => agree_jet (h θ) hq,
    fun hF q hq θ => agree_DP (h θ) hF hq,
    fun t ht s θ => ⟨Set.ext fun x => by
      exact Eq.congr_left (h θ (t,x) ht),agree_area (h θ) ht s⟩,
    fun s θ => agree_face (h θ) s⟩

/-- The same statement in the original labels. For the plus sign the value `v` of the common phase
at `ω` is the value `-v` at `-ω`. The data, projected derivatives, sections, areas and faces of
`(+,-ω)` are those of `(-,ω)`. -/
theorem original_labels (θ : Sphere) :
    (∀ t ∈ Icc 0 X.S, ∀ (x : Space) (v : ℝ),
      X.T.u minus (t,x,θ) = v ↔ X.T.u plus (t,x,-θ) = -v) ∧
    (∀ q : Event, q.1 ∈ Icc 0 X.S →
      (X.T.phase plus).jet q (-θ) = (X.T.phase minus).jet q θ) ∧
    (∀ {r : ℕ} {F G : Event → Event [×r]→L[ℝ] ℝ}, (∀ q : Event, q.1 ∈ Icc 0 X.S → F q = G q) →
      ∀ q : Event, q.1 ∈ Icc 0 X.S →
        (X.T.phase plus).DP (-θ) F q = (X.T.phase minus).DP θ G q) ∧
    (∀ t ∈ Icc 0 X.S, ∀ c, faceArea X.T plus (-θ) c t = faceArea X.T minus θ c t) ∧
    ∀ c r, ownFace X.T plus (-θ) c r = ownFace X.T minus θ c r ∧
      faceMeasure X.T plus (-θ) c r = faceMeasure X.T minus θ c r := by
  have h (q : Event) (hq : q.1 ∈ Icc 0 X.S) :
      (X.T.phase plus).phase (-θ) q = (X.T.phase minus).phase θ q := by
    change -(1 * X.T.u plus (q.1,q.2,-θ)) = -(-1 * X.T.u minus (q.1,q.2,θ))
    rw [X.initial.2 q.1 hq q.2 θ]
    ring
  have hf (c r : ℝ) : ownFace X.T plus (-θ) c r = ownFace X.T minus θ c r :=
    congrArg (Measure.restrict · _) (agree_face h (-c))
  exact ⟨fun t ht x v => by rw [X.initial.2 t ht x θ,neg_eq_iff_eq_neg],
    fun q hq => agree_jet h hq,fun hF q hq => agree_DP h hF hq,
    fun t ht c => agree_area h ht (-c),
    fun c r => ⟨hf c r,congrArg (Measure.withDensity · _) (hf c r)⟩⟩

end Base

end Curvature.Aggregation.PrefixData
