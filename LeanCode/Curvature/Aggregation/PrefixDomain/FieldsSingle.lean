import Curvature.Aggregation.PrefixDomain.Choices
import Curvature.Aggregation.PrefixHeat.ScalarRays
import Curvature.Aggregation.PrefixSeparation.Separation

/-!
# The section bounds of the signed preparation domain

Lemma `st:fd147-3:domain`, field (3) and the scalar rows of the products. Every signed prefix of a
datum has the values of `u₋` on the closed slab. So the lengths of `∇_PN`, `∇_NN`, `G_b` and
`D_PG_b` and all face and section norms are those of `u₋`, and the individual estimates at `K` give
the section bounds, `|f_r| ≤ Ke_r` and the bound `Kη` for the sum of the five norms of the lapse
row. The separation lemma gives the chord bounds and the sign for every ordered pair.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixDomain

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (SamePhase SameValues)
open Optical.NormalData (Event Sign minus)
open PrefixData
open Strategy.Provisional

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-! ### The values of `u₋` -/

/-- The lengths of `G_b`, `D_PG_b` and `∇_PN` agree for two phases with the same values on the
closed slab. -/
theorem lengths_same {J : Time.Domain} {D D' : NormalSlab J Space Space} {P : SpherePhase D}
    {P' : SpherePhase D'} (h : SamePhase P P') {q : Event} (hq : q.1 ∈ J.carrier) (θ : Sphere) :
    slopeLength P θ q = slopeLength P' θ q ∧ slopeScreen P θ q = slopeScreen P' θ q ∧
      screenTurnLength P θ q = screenTurnLength P' θ q := by
  have h₁ : SameValues J (fun p => Real.log (P.b p θ)) fun p => Real.log (P'.b p θ) :=
    fun p hp => congrArg Real.log (h.b hp θ)
  have h₂ : SameValues J (logSlope P θ) (logSlope P' θ) :=
    fun p hp => congrArg one (h.gradP hp θ h₁)
  have h₃ : SameValues J (fun p => PhaseSlab.normal P p θ) fun p => PhaseSlab.normal P' p θ :=
    fun p hp => congrArg Prod.snd (h.N hp θ)
  have h₄ : normalScreen P θ q = normalScreen P' θ q := by
    rw [normalScreen,normalScreen,h.slab.slice hq,h.slab.covE hq h₃,h.proj hq θ]
  refine ⟨(h.size hq θ _).trans (congrArg (P'.size q θ) (h₂ q hq)),
    (h.size hq θ _).trans (congrArg (P'.size q θ) (h.nabla hq θ h₂)),?_⟩
  rw [screenTurnLength,screenTurnLength,h₄]
  exact h.slab.size hq _

section Transfer
variable {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ} {X : Base.{u} C μ ε}
    {Λ : ℝ} {h : UniformDatum X.T Λ} {L : LabelCharts h} {K : ℝ} {hK : 1 ≤ K} {κ : CapConstants}
    {s : ∀ j, CapSystem κ j} {σ : Sign}
    {Z : SignedPrefix (C.signedChoices hK κ) X.S X.record.q.η} (hZ : X.IsSigned L hK s σ Z)
include hZ

/-- The section norms of `∇_PN` and `∇_NN` are those of `u₋`. -/
theorem turns_eq {t : ℝ} (ht : t ∈ Icc 0 X.S) (v : ℝ) (θ : Sphere) :
    eLpNorm (fun x => screenTurnLength Z.phase θ (t,x)) 2 (Z.area t v θ) =
        eLpNorm (fun x => screenTurnLength X.phase θ (t,x)) 2
          (PhaseSlab.sectionArea X.phase t v θ) ∧
      eLpNorm (fun x => normalTurnLength Z.phase θ (t,x)) 2 (Z.area t v θ) =
        eLpNorm (fun x => normalTurnLength X.phase θ (t,x)) 2
          (PhaseSlab.sectionArea X.phase t v θ) := by
  rw [hZ.area_eq ht v θ]
  exact ⟨congrArg (eLpNorm · 2 _) (funext fun x =>
      (lengths_same hZ.same (q := (t,x)) ht θ).2.2),
    congrArg (eLpNorm · 2 _) (funext fun x => hZ.turn_eq (q := (t,x)) ht θ)⟩

/-- The sum of the five norms of the lapse row is at most the one of `u₋`. -/
theorem slopeSum_le : Z.slopeSum ≤ coefficientSum X.T := by
  have ho {f g : Event → Sphere → ℝ} (d : ℝ≥0∞)
      (hf : ∀ q : Event, q.1 ∈ Icc 0 X.S → ∀ θ, f q θ = g q θ) :
      Z.charted.own univ d f ≤ ownNorm X.T univ d g :=
    iSup₂_mono fun θ _ => iSup_mono fun v => (hZ.norm_eq (fun q hq => hf q hq θ) d v θ).le
  refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) (le_of_eq ?_)) (le_of_eq ?_)
  · exact ho 6 fun q hq θ => (lengths_same hZ.same hq θ).1
  · refine iSup₂_le fun t ht => iSup_le fun v => iSup_le fun θ => ?_
    rw [hZ.area_eq ht v θ]
    refine le_trans (le_of_eq ?_) (sectionNorm_le_iff.mp le_rfl θ (mem_univ θ) t ht v)
    exact congrArg (eLpNorm · 4 _) (funext fun x =>
      (lengths_same hZ.same (q := (t,x)) ht θ).1)
  · exact ho 2 fun q hq θ => (lengths_same hZ.same hq θ).2.1
  · exact congrArg (fun T : Dispersive.Rays.TransportedDatum X.S =>
      eLpNorm (secondLength T.slab) 6 (PhaseSlab.slabVolume T.slab)) hZ.datum
  · exact congrArg (fun T : Dispersive.Rays.TransportedDatum X.S =>
      ⨆ q ∈ Icc 0 X.S ×ˢ (univ : Set Space),
        ‖gradientLength T.slab (fun p => Real.log (T.slab.n p)) q‖ₑ) hZ.datum

end Transfer

/-! ### Field (3) -/

/-- The bound `|τ| ≤ Kη` at every angle, from the caps which cover the sphere. -/
theorem trace_le {G : FullChoices.{u} p} {μ : Multipliers G.low} {ε : ℝ}
    {X : Base.{u} G.toBaseChoices μ ε} {D : Domain G.toDomainChoices X}
    (H : IndividualEstimates X D G.cap G.comparisons.spec.1.2.2.2.2.1 G.comparisons.Ksh)
    (hc : ∀ (σ : Sign) (Z : SignedPrefix G.choices.signed X.S X.record.q.η),
      X.IsSigned D.labels.toLabelCharts G.comparisons.spec.1.2.2.2.2.1 G.cap.system σ Z →
        ∀ s : CapChoice Z, s.Chord G.comparisons.K)
    {q : Event} (hq : q.1 ∈ Icc 0 X.S) (θ : Sphere) :
    |PhaseSlab.tau X.phase q θ| ≤ G.comparisons.K * X.record.q.η := by
  obtain ⟨Z,hZ,-,h,-⟩ := H.signed minus
  obtain ⟨s,hj,-,-,hθ⟩ := exists_capChoice (X := Z) 0 0 θ
  have hθ' : θ ∈ (Z.system s.j).B s.ν := hj.symm ▸ hθ
  have h₁ := (h (s.transportCap Z.comparedAt (hc minus Z hZ s)) rfl).trace q hq θ
    (s.weighted_spec.1.ge hθ')
  exact (congrArg abs (hZ.symbols hq θ).2.1).ge.trans h₁

/-- **Field (3) of the signed preparation domain** with the pointwise bound of the symbols and the
sum of the lapse row. The section bound and the chord constant are `K`, and the base is `A`. -/
theorem exists_single (G : FullChoices.{u} p) (N : DomainNumbers G) :
    G.toDomainChoices.Small.{u} fun X D => ∀ (σ : Sign)
      (Z : SignedPrefix N.optical.toPrefixChoices X.S X.record.q.η),
      X.IsSigned D.labels.toLabelCharts G.comparisons.spec.1.2.2.2.2.1 G.cap.system σ Z →
        SectionField Z N.optical.Kf N.optical.Kch N.optical.base ∧
        (∀ (r : ℕ) (q : Event), q.1 ∈ Icc 0 X.S → ∀ θ, |Z.f r q θ| ≤ G.comparisons.K * Z.e r) ∧
        Z.slopeSum ≤ ENNReal.ofReal (G.comparisons.K * X.record.q.η) := by
  obtain ⟨η₁,h₁,H₁⟩ := G.individual
  obtain ⟨η₂,h₂,H₂⟩ := prefix_separation G
  refine ⟨min η₁ η₂,⟨lt_min h₁.1 h₂.1,(min_le_left _ _).trans h₁.2⟩,fun X D hX σ Z hZ => ?_⟩
  have H := H₁ X D (hX.trans (min_le_left _ _))
  have hS := H₂ X D (hX.trans (min_le_right _ _))
  refine ⟨⟨N.optical.margins,fun t ht v θ => ?_,fun j k o ho α hα α' hα' q hq => ?_⟩,
    fun r q hq θ => ?_,(slopeSum_le hZ).trans H.coefficients⟩
  · obtain ⟨e₁,e₂⟩ := turns_eq hZ ht v θ
    exact (congrArg₂ (· + ·) e₁ e₂).trans_le (H.normals θ v t ht)
  · let P : PairChoice Z :=
      ⟨⟨j,0,k,0,⟨measurable_const,fun _ _ => rfl,MemLp.zero⟩⟩,![o.1,o.2],ho⟩
    obtain ⟨e₁,e₂,e₃⟩ := (((hS σ).2 Z hZ).2.1 P).chord q hq α hα α' hα'
    exact ⟨e₁,e₂,le_trans (by norm_num) e₃⟩
  · exact (PrefixHeat.symbol_value r hq θ).2 ((congrArg abs (hZ.symbols hq θ).2.1).trans_le
      (trace_le H (fun σ Z hZ => ((hS σ).2 Z hZ).1) hq θ))

end Curvature.Aggregation.PrefixDomain
