import Curvature.LowReference.Export.Result
import Curvature.LowReference.Normal.Development
import Curvature.Registration.StripData.Reference
import Curvature.Terminal.UnitSystem.CapItem

/-!
# The forward development of an export

Step 2 of `st:a21-terminal-packet:actual`. Each member is a smooth normalized maximal development
with both caps, by `st:low-reference:development`(2) on the product of length one. In the clock
`qτ` the export has the clock `s = q(qs)` of the selected product, and the charts of its leaves are
the transported charts of the same leaves. Its product `Y(qs,x)` agrees with `X(s,x)` on
`[0,1] × ℝ³`. The initial forms are `(g♯,qk♯)`. They depend on the joined pair only, so both the
development and the cap `(g♯,k♯)` belong to every reference datum with these joined fields.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal.UnitBounds

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Harmonic (X)
open Initial.Annulus (Parameters)
open LowReference.Export (sign_cancel)
open LowReference.Selected (BufferNumbers SelectedProduct SignedDatum SignedNumbers)
open MaximalSlab (transferCharts)
open Registration (UnitTime.forward UnitTime.sign UnitTime.toForward UnitTime.zero joined
  Sharp.Valid Sharp.forwardSecond Sharp.metric Sharp.second)
open Restart.GraphSlab (interval)
open Strategy.NormalGraph (SpaceData)
open Temporal (Leaf)
open Terminal (InputChoices PreparedInput)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

/-! ### Two transports of the charts of the leaves -/

section Charts

theorem transfer_twice {M : Type*} [TopologicalSpace M] {L₀ L₁ L₂ : M → Prop} (e₁ : L₀ = L₁)
    (e₂ : L₁ = L₂) (i : ChartedSpace X (Subtype L₂)) :
    @transferCharts M _ L₀ L₁ e₁ (@transferCharts M _ L₁ L₂ e₂ i) =
      @transferCharts M _ L₀ L₂ (e₁.trans e₂) i := by
  subst e₁ e₂
  rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] {J : Time.Forward}
    {g : BilinearField I M} {t t' : M → ℝ} {D : MaximalData} {ι : D.M → M} {F : ℝ × D.M → M}

/-- A development for an equal clock, with the transported charts of the same leaves. -/
theorem development_clock [i : ∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [m : ∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J.toDomain t s)] (d : Development D I J g t ι F)
    (ht : t' = t) (i' : ∀ s : J, ChartedSpace X (Leaf J.toDomain t' s))
    (m' : ∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J.toDomain t' s))
    (h : ∀ s : J, ∃ (r : J) (_ : r = s) (e : (fun p => t' p = s.val) = fun p => t p = r.val),
      i' s = @transferCharts M _ _ _ e (i r)) : Development D I J g t' ι F := by
  subst ht
  have hi : i' = i := by
    funext s
    obtain ⟨r,rfl,e,he⟩ := h s
    exact he
  subst hi
  exact d

end Charts

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p}

section Product

variable {N : BufferNumbers} {D : PreparedInput P} (R : SelectedProduct.{u} N D 1) (b : Bool)

/-- The forward clock of the export is `q(qs) = s`. -/
theorem forward_clock : (R.exported b).forwardClock = R.t := by
  funext q
  cases b
  · exact one_mul (R.t q)
  · change -(UnitTime.sign true * R.t q) = R.t q
    simp [UnitTime.sign]

/-- The development of the selected product in the forward clock of the export. -/
theorem forward_development :
    letI := (UnitTime.toForward b).charts (t := (R.exported b).τ)
    letI := (UnitTime.toForward b).manifold (t := (R.exported b).τ)
    Development (M := (R.exported b).M) D.space.datum A₄ UnitTime.forward (R.exported b).g
      (R.exported b).forwardClock R.ι R.F := by
  letI := (R.toExport b).charts (t := R.t)
  letI := (R.toExport b).manifold (t := R.t)
  refine development_clock (J := interval R.positive) R.development (forward_clock R b)
    ((UnitTime.toForward b).charts (t := (R.exported b).τ))
    ((UnitTime.toForward b).manifold (t := (R.exported b).τ)) fun s => ?_
  have e₁ := (UnitTime.toForward b).predicate (R.exported b).τ s
  have e₂ := (R.toExport b).predicate R.t ((UnitTime.toForward b).index.symm s)
  refine ⟨(R.toExport b).index.symm ((UnitTime.toForward b).index.symm s),?_,e₁.trans e₂,
    transfer_twice e₁ e₂ (R.leafCharts _)⟩
  apply Subtype.ext
  cases b
  · exact one_mul s.val
  · change UnitTime.sign true * -s.val = s.val
    simp [UnitTime.sign]

/-- The forward product of the export starts at the initial map of the selected product. -/
theorem forward_start (x : X) : (R.exported b).forwardProduct (0,x) = (R.exported b).cap x ∧
    (R.exported b).forwardProduct (0,x) = R.F (0,x) := by
  have h : (UnitTime.toForward b).e.symm 0 = 0 := by
    cases b
    · rfl
    · exact neg_zero
  have h₁ : (R.exported b).forwardProduct (0,x) = (R.exported b).Y (0,x) :=
    congrArg (fun r => (R.exported b).Y (r,x)) h
  refine ⟨h₁.trans ((R.exported b).Y_zero x),h₁.trans ?_⟩
  refine (R.exported_point b (UnitTime.zero b).property x).trans ?_
  exact congrArg (fun r => R.F (r,x)) (mul_zero _)

end Product

/-! ### The record and the cap for all reference data of the joined pair -/

variable {q : SignedNumbers} {Y : SignedDatum A q} {hY : Y.Prepared P}

/-- The forward cap `(g♯,qk♯)` for every reference datum with the same joined fields. -/
theorem joined_cap {b : Bool} (hb : UnitTime.sign b = Y.sign.val)
    {D : Extension.Classical.ReferenceData A} (hD : joined D = joined Y.datum) :
    (Y.prepared hY).metric = Sharp.metric D ∧
      (Y.prepared hY).second = Sharp.forwardSecond D b := by
  obtain ⟨h₁,h₂⟩ := Y.forward_cap hY
  obtain ⟨k₁,k₂⟩ := UnitSystem.scaled_congr hD
  refine ⟨h₁.trans k₁,h₂.trans ?_⟩
  rw [k₂,← hb]
  funext x
  cases b
  · exact one_smul ℝ (Sharp.second D x)
  · exact neg_one_smul ℝ (Sharp.second D x)

theorem SpaceData.valid {b : Bool} {D : Extension.Classical.ReferenceData A}
    (h : SpaceData (Sharp.metric D) (Sharp.forwardSecond D b)) : Sharp.Valid D b :=
  ⟨h.metric,h.complete,h.regular,h.symmetric,h.constraints⟩

/-- The export with the sign of the datum is a forward development and has the cap `z♯` at zero, for
every reference datum with the joined fields of the signed datum. -/
theorem exported_record (V : Y.ProvisionalProduct.{u} hY 1) {b : Bool}
    (hb : UnitTime.sign b = Y.sign.val) {D : Extension.Classical.ReferenceData A}
    (hD : joined D = joined Y.datum) :
    (V.product.exported b).ForwardRecord D ∧ (V.product.exported b).Cap D := by
  obtain ⟨hg,hk⟩ := joined_cap (hY := hY) hb hD
  have hs : SpaceData (Sharp.metric D) (Sharp.forwardSecond D b) := by
    rw [← hg,← hk]
    exact (Y.prepared hY).space
  constructor
  · letI := (UnitTime.toForward b).charts (t := (V.product.exported b).τ)
    letI := (UnitTime.toForward b).manifold (t := (V.product.exported b).τ)
    refine ⟨SpaceData.valid hs,?_⟩
    exact LowReference.NormalDevelopment.change (forward_development V.product b) hs hg hk
      ((UnitTime.toForward b).param (V.product.exported b).slab.space.slab.clock
        (V.product.exported b).param)
      (fun x => (forward_start V.product b x).2) (fun x => (forward_start V.product b x).1)
  · obtain ⟨h₁,h₂⟩ := Y.exported_cap V hb
    obtain ⟨k₁,k₂⟩ := UnitSystem.scaled_congr hD
    exact ⟨h₁.trans k₁,h₂.trans k₂⟩

end Curvature.Terminal.UnitBounds
