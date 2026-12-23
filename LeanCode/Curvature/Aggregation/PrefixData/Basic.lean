import Curvature.Aggregation.PrefixData.Choices
import Curvature.Aggregation.PrefixData.Orientation
import Curvature.NormalRecord.Fields
import Curvature.NormalRecord.Geometry
import Curvature.Strategy.Provisional.CapEvolution
import Curvature.Strategy.Provisional.Tails.CapLabels

/-!
# The selected prefix input

Fields (1) and (2) of `st:zp-s147:prefix-data`. At choices fixed before `C₀,M`, an input is a
normal record of that size whose distortion bound, `η` and `β_w = M²ε` satisfy the prescribed
tests, with one oriented basis of each projection plane. The basis at `ω` serves the minus sign at
`ω` and the plus sign at `-ω`. Every other field is a property of the record. In particular the
transported graph labels are positive for both signs, and the exterior record at size `m` holds
with the same annular sequence.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

universe u

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere planeAt)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers Record)
open Optical.NormalData (Sign plus minus)
open Optical.NormalizedPhase (AngularBasis)
open Strategy.NormalGraph (prefixConstant)
open Strategy.Provisional

/-- The projection planes at `ω` and `-σω` agree. -/
theorem plane_seedArgument (σ : Sign) (θ : Sphere) : planeAt (seedArgument σ θ) = planeAt θ := by
  rcases Optical.NormalData.signs σ with rfl | rfl
  · rw [seedArgument_plus,Initial.SignedChart.plane_neg]
  · rw [seedArgument_minus]

/-- One family of bases for both signs. The vectors for `(σ,ω)` are those at the angle `-σω`, so
`(+,-ω)` and `(-,ω)` have the same basis. -/
def signedBasis (a : ∀ θ : Sphere, AngularBasis θ) (σ : Sign) (θ : Sphere) : AngularBasis θ :=
  (a (seedArgument σ θ)).map (.ofEq _ _ (plane_seedArgument σ θ))

theorem signedBasis_apply (a : ∀ θ : Sphere, AngularBasis θ) (σ : Sign) (θ : Sphere) (i : Fin 2) :
    (signedBasis a σ θ i : Space) = a (seedArgument σ θ) i := by
  rw [signedBasis,OrthonormalBasis.map_apply,LinearIsometryEquiv.coe_ofEq_apply]

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- **Definition** `st:zp-s147:prefix-data`, fields (1) and (2), at fixed choices of fields (1)–(3).
The normal record contains the selected datum, its cap, both phases, the frame, the scalar tests
and the exterior conclusions. -/
structure Base (C : BaseChoices p) (μ : Multipliers C.low) (ε : ℝ) where
  record : Record.{u} μ ε
  /-- The distortion bound `d_*` satisfies its tolerance. -/
  distortion : μ.d ≤ C.tolerance
  /-- `η = C₀Mε` is within the optical range. -/
  optical : record.q.η ≤ C.optical
  /-- `β_w = M²ε` is within the first energy range. -/
  energy : record.q.β ≤ C.energy
  /-- The projection basis at `ω`, for the minus sign at `ω` and the plus sign at `-ω`. -/
  basis : ∀ θ : Sphere, AngularBasis θ
  oriented : ∀ θ : Sphere, 0 < planeSign record.datum.framed θ (basis θ 0) (basis θ 1)

/-- The input at all choices of `st:zp-s147:prefix-data`. The cap parameters of field (4) are part
of the choices and do not depend on the product. -/
abbrev Input {b : CapBounds} (C : Choices p b) (μ : Multipliers C.low) (ε : ℝ) :=
  Base.{u} C.toBaseChoices μ ε

namespace Base

variable {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ}

/-- A normal record that satisfies the tests is an input. -/
def ofRecord (N : Record.{u} μ ε) (h₁ : μ.d ≤ C.tolerance) (h₂ : N.q.η ≤ C.optical)
    (h₃ : N.q.β ≤ C.energy) : Base C μ ε where
  record := N
  distortion := h₁
  optical := h₂
  energy := h₃
  basis θ := (exists_planeBasis N.datum.framed θ).choose
  oriented θ := (exists_planeBasis N.datum.framed θ).choose_spec

variable (X : Base.{u} C μ ε)

/-- The length `S` of the slab. -/
abbrev S : ℝ := X.record.S

/-- The datum of the two transported phases. -/
abbrev T : TransportedDatum X.S := X.record.datum.geometry.transported

/-- The orientation of the adapted frame. -/
def orientation : X.T.slab.Oriented :=
  Strategy.Provisional.oriented X.record.datum.framed

/-- The projection bases of the two signs. -/
def plane (σ : Sign) (θ : Sphere) : AngularBasis θ := signedBasis X.basis σ θ

/-- The plus sign at `-ω` and the minus sign at `ω` have the same projection coordinates. -/
theorem plane_agree (θ : Sphere) :
    (∀ i, (X.plane plus (-θ) i : Space) = X.plane minus θ i) ∧
      ∀ x, planeCoordinates (X.plane plus (-θ)) x = planeCoordinates (X.plane minus θ) x := by
  have h (i : Fin 2) : (X.plane plus (-θ) i : Space) = X.plane minus θ i := by
    rw [plane,plane,signedBasis_apply,signedBasis_apply,seedArgument_plus,seedArgument_minus,
      neg_neg]
  refine ⟨h,fun x => ?_⟩
  ext i
  exact congrArg (⟪·,x⟫) (h i)

/-- The numbers of field (1): `0 < S ≤ 1`, `m = Mε`, `η = C₀m`, `β_w = Mm` with their tests,
`0 < d_* ≤ 1`, `e^{2d_*} ≤ 4/3`, `C_prep d_b ≤ ε`, the cap test `a ≤ min(η₁,ε_g)` for both signs,
and `C₀ ≥ max{16,C_prep}`, `C_prep ≥ 2`, `M ≥ 1`. -/
theorem numbers : X.S ∈ Ioc (0:ℝ) 1 ∧
    (X.record.q.m = μ.M * ε ∧ X.record.q.η = μ.C₀ * (μ.M * ε) ∧ X.record.q.β = μ.M * (μ.M * ε)) ∧
    (X.record.q.η ≤ C.optical ∧ X.record.q.β ≤ C.energy ∧ X.record.q.η ≤ 1) ∧
    (0 < μ.d ∧ μ.d ≤ C.tolerance ∧ μ.d ≤ 1 ∧ Real.exp (2 * μ.d) ≤ 4/3) ∧
    C.low.Cprep * X.record.buffer ≤ ε ∧
    (0 ≤ X.record.capSize ∧ X.record.capSize ≤ min p.η₁ C.low.choices.threshold ∧
      ∀ s : Sign, (Strategy.Selected.signed X.record.datum.D s).d.η.toReal = X.record.capSize) ∧
    2 ≤ C.low.Cprep ∧ max 16 C.low.Cprep ≤ μ.C₀ ∧ 1 ≤ μ.M := by
  have h := X.record.capSize_le
  have h' := μ.numbers_eq X.record.scale
  exact ⟨X.record.length,⟨h'.1,h'.2.1,h'.2.2.1⟩,⟨X.optical,X.energy,X.record.unit⟩,
    ⟨μ.range.1,X.distortion,μ.range.2,X.record.tolerance⟩,X.record.sizes.1,
    ⟨h.1,h.2.1,h.2.2.2⟩,C.low.two_le_Cprep,μ.lower,μ.one_le_M⟩

/-- `1/2 ≤ n ≤ 1` and `1/2 ≤ g ≤ 2` in the normal labels on the whole slab. -/
theorem uniform : UniformDatum X.T 2 where
  one := one_le_two
  lapse t ht x := (X.record.lapse ht).1 x
  comparison t ht x v := by
    rw [← one_div]
    exact X.record.metric_two ht x v

/-- The caps of the two phases are `u_-(0,x,ω) = U(x,ω)` and `u_+(0,x,ω) = -U(x,-ω)`. The seed is
`x·ω` for `|x| ≥ 3/2`, and everywhere at cap size zero. Hence `v_σ(0,x,ω) = -U(x,-σω)`. -/
theorem caps (x : Space) (θ : Sphere) : X.T.u minus (0,x,θ) = X.record.datum.U (x,θ) ∧
    X.T.u plus (0,x,θ) = -X.record.datum.U (x,-θ) ∧
    (∀ σ, X.T.v σ (0,x) θ = -X.record.datum.U (x,seedArgument σ θ)) ∧
    (3/2 ≤ ‖x‖ ∨ X.record.capSize = 0 → X.record.datum.U (x,θ) = ⟪x,θ.val⟫) := by
  have h := X.record.datum.cap_values
  refine ⟨h.incoming x θ,h.outgoing x θ,fun σ => h.v σ x θ,fun hx => ?_⟩
  rcases hx with hx | hx
  · exact (C.low.choices.U_graph X.record.datum.input X.record.datum.threshold).2.2.1 x hx θ
  · exact C.low.choices.U_zero X.record.datum.input X.record.datum.threshold
      ((X.record.capSize_le.2.2.2 X.record.datum.s).trans hx) x θ

/-- The transported graph charts that start from the projection labels in these bases are positive
in the screen orientation, for both signs. -/
theorem positive {σ : Sign} {θ : Sphere} (Φ : FaceChart X.T σ θ)
    (h : ∀ x, Φ.inverse (0,x) = graphLabels X.T σ (X.plane σ θ) x) : Φ.Positive X.orientation := by
  refine (positive_iff_sign X.record.datum.geometry X.uniform (ν := (seedArgument σ θ).val)
    (fun x hx => ?_) _ Φ h).mpr ?_
  · rw [(X.caps x θ).2.2.1 σ,(X.caps x _).2.2.2 (.inl hx)]
  · rw [plane,signedBasis_apply,signedBasis_apply]
    exact X.oriented _

/-- Transported graph and angular charts in the common bases are labels of `st:fd152-2:labels`. -/
def labels (L : LabelCharts X.uniform) (h : L.plane = X.plane) :
    PrefixLabels X.uniform X.orientation :=
  { L with
    positive := fun σ θ => X.positive _ fun x => by
      refine (L.graph_symm σ θ 0 (zero_time X.T) x).trans ?_
      rw [X.uniform.back_zero,h] }

/-- For small cap size the transported charts exist in the common projection bases and in all round
bases. The threshold precedes the multipliers and the product. -/
theorem exists_labels (C : BaseChoices p) : ∃ a₀ : ℝ, 0 < a₀ ∧
    ∀ {μ : Multipliers C.low} {ε : ℝ} (X : Base.{u} C μ ε), X.record.capSize ≤ a₀ →
      ∀ round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ,
        ∃ L : PrefixLabels X.uniform X.orientation, L.plane = X.plane ∧ L.round = round := by
  obtain ⟨a₀,_,ha,-,H⟩ := Tails.exists_cap_labels C.low.choices.toPreparation one_pos
  refine ⟨a₀,ha.1,fun X hX round => ?_⟩
  obtain ⟨g,f,hg,hf,-⟩ := H X.record.datum.input X.record.datum.threshold
    ((X.record.capSize_le.2.2.2 X.record.datum.s).le.trans hX) X.record.datum.cap_values X.plane
    round
  exact ⟨X.labels (.ofInitial X.plane round g f hg hf) rfl,rfl,rfl⟩

end Base

end Curvature.Aggregation.PrefixData
