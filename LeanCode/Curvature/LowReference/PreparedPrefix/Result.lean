import Curvature.Aggregation.PrefixData.Optical
import Curvature.LowReference.PreparedPrefix.Input

/-!
# The selected prefix input on the product of a normal record

Lemma `st:fd180-5:prepared`. All choices of `st:zp-s147:prefix-data` are fixed before `C₀,M`,
including the radial choices of (3) and the cap parameters and systems of (4). The number `a_q` has
the property of `st:fd152-4:prefix-inputs` at their preparation. A normal record with the distortion
test, both size tests on `η = C₀Mε` and `M²ε`, and `η ≤ a_q` gives the selected input on the same
product. Its phases are the original ordered phases, and both increasing branches are `u_-`.

The projection bases of the input are the common positive bases of the transported charts of
`st:fd152-4:prefix-inputs`. At every level and closed time the graph chart gives global labels of
the physical section, whose metric has a finite comparison. This comparison can depend on the
product and is used only to construct the closed scalar and screen forms in `L²(dA_t)`. The
remaining clauses of the definition hold for every input: the numbers, cap and seed (`Base.numbers`,
`cap`, `caps`), the scalar tests, the physical alternative and the traces on every prefix
(`Base.fields`, `traces`), the exterior data at `2e^{2d_*}` with its sequence at `m`
(`Base.exterior`), the measures and singletons (`lintegral_measures`, `measures_singleton`), the
zero class on exceptional sections (`sectionClass`), the cutoffs (`BaseChoices.cutoffs_spec`) and
the cap systems (`CapParameters.distances`, `weights`).
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

universe u

namespace Curvature.LowReference.PreparedPrefix

open Aggregation (increasing)
open Aggregation.PrefixData
open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Heat (ClosedForm coord)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers QualitativeGuarantee Record exists_qualitative)
open Optical.Alignment (FaceSetting.lift slabConn)
open Optical.NormalData (Event Sign plus minus)
open Optical.NormalizedPhase (AngularBasis SmoothFrame)
open Optical.Transported (Along.cov)
open Strategy.Provisional

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-! ### The forms of a physical section -/

section Forms
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The bounded calculus of a closed nonnegative form on real classes with the common profile of
order 64. It is continuous and contractive and contains the resolvent. The blocks are
`P_{-1} = Q_{-1}` and `P_l = Q_l-Q_{l-1}` for `l ≥ 0`, and they sum to the identity. -/
structure CommonBlocks (C : BaseChoices p) {F : ClosedForm E V} (B : F.Conjugation) : Prop where
  continuous : Continuous B.op
  contractive : ∀ g, ‖B.op g‖ ≤ ‖g‖
  resolvent : B.op coord = B.resolvent
  bottom : C.profile.H B.op 0 = B.flow.Q C.profile.n (-1)
  difference : ∀ l : ℕ, C.profile.H B.op (l+1) =
    B.flow.Q C.profile.n l - B.flow.Q C.profile.n ((l:ℤ)-1)
  sum : ∀ x, HasSum (fun j => C.profile.H B.op j x) x

theorem commonBlocks (C : BaseChoices p) {F : ClosedForm E V} (B : F.Conjugation) :
    CommonBlocks C B := by
  obtain ⟨⟨h₁,h₂,h₃⟩,h₄,h₅,h₆⟩ := C.blocks B
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

end Forms

section Sections
variable {S D : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere}

/-- The physical section `{v_σ(t,·,ω) = c}` in the labels of a transported chart with the full
comparison `D`, and its closed forms in `L²(dA_t)`. -/
structure SectionForms (C : BaseChoices p) (Φ : FaceChart T σ θ) (hD : 1 ≤ D)
    (h : Φ.Comparison D) (c : ℝ) {t : ℝ} (ht : t ∈ Icc 0 S) : Prop where
  /-- The labels at the level `c` are the points of the section. -/
  level : ∀ x, T.v σ (t,x) θ = c ↔ ∃ y : R₂, Φ.X (t,(c,y)) = x
  /-- `D⁻¹|Y|² ≤ γ(Y,Y) ≤ D|Y|²`. -/
  comparison : ∀ y Y : R₂, D⁻¹ * ‖Y‖^2 ≤ labelMetric Φ c (t,y) Y Y ∧
    labelMetric Φ c (t,y) Y Y ≤ D * ‖Y‖^2
  /-- The area `dA_t` of the section is the measure `√(det γ) dy` of the labels. -/
  area : faceArea T σ θ c t = (labelPlane Φ c hD h ht).μ.map fun y => Φ.X (t,(c,y))
  /-- The projection of the spacetime connection to the screen is the Levi-Civita connection of the
  metric `γ`. -/
  connection : ∀ y v u w : R₂, T.slab.metric (Φ.face c (t,y))
    (Along.cov (Icc (0:ℝ) S ×ˢ (univ : Set R₂)) (Φ.face c) (slabConn T) (0,v)
      (fun z => FaceSetting.lift Φ c z u) (t,y)) (FaceSetting.lift Φ c (t,y) w) =
    (labelPlane Φ c hD h ht).g y
      (Curvature.Chart.christoffel (labelPlane Φ c hD h ht).g y v u) w
  /-- The closed scalar gradient form. -/
  scalar : CommonBlocks C (scalarForm Φ c hD h ht)
  /-- The closed form of the screen connection on covariant tensors of every degree. -/
  screen : ∀ r : ℕ, CommonBlocks C (screenForm Φ c hD h ht r)

theorem sectionForms (C : BaseChoices p) (Φ : FaceChart T σ θ) (hD : 1 ≤ D)
    (h : Φ.Comparison D) (c : ℝ) {t : ℝ} (ht : t ∈ Icc 0 S) : SectionForms C Φ hD h c ht where
  level x := by
    constructor
    · intro hx
      have h₁ : Φ.X (t,Φ.inverse (t,x)) = x := Φ.slices.left t ht x
      have h₂ : (Φ.inverse (t,x)).1 = c := by
        rw [← Φ.level t ht,h₁,hx]
      exact ⟨(Φ.inverse (t,x)).2,(congrArg (fun a => Φ.X (t,(a,(Φ.inverse (t,x)).2))) h₂.symm).trans
        h₁⟩
    · rintro ⟨y,rfl⟩
      exact Φ.level t ht (c,y)
  comparison := (labelPlane Φ c hD h ht).bounds
  area := labelPlane_area Φ c hD h ht
  connection := labelPlane_connection Φ c hD h ht
  scalar := commonBlocks C _
  screen _ := commonBlocks C _

/-- The derivative of `u_σ` along `T` is `-σ|∇u_σ|`, and `|∇u_σ| = b⁻¹` is positive. -/
theorem rate_sign (T : TransportedDatum S) (σ : Sign) {q : Event} (hq : q.1 ∈ Icc 0 S)
    (θ : Sphere) : T.slab.rate q (fun q => T.u σ (q.1,q.2,θ)) = -σ.val * (T.b σ q θ)⁻¹ ∧
      0 < (T.b σ q θ)⁻¹ := by
  refine ⟨?_,inv_pos.mpr (T.b_pos hq)⟩
  rw [T.equation σ q hq θ,T.grad_u hq,T.length_smul,TransportedDatum.sign_abs,one_mul,
    ← T.b_inv hq]

end Sections

/-! ### The lemma -/

/-- The charts, phases and sections of a selected input `X` with the transported charts `R`. -/
structure PreparedFields {b : CapBounds} {C : Choices p b} {μ : Multipliers C.low} {ε : ℝ}
    (X : Input.{u} C μ ε) (R : Charts X.record) (K : ℝ) : Prop where
  /-- The conclusions of `st:fd152-4:prefix-inputs`: the charts are smooth through both caps, their
  bases are common, the normalized phases of `(+,ω)` and `(-,-ω)` agree, and on every prefix the
  records have the same charts. -/
  charts : PrefixConclusions R K
  /-- The projection bases of the input are those of the charts, for both signs. -/
  plane : X.plane = R.plane
  /-- The transported graph charts of `(+,-ω)` and `(-,ω)` agree on the closed interval. -/
  graphs : ∀ θ : Sphere, ∀ t ∈ Icc 0 X.S, ∀ q, R.graph plus (-θ) t q = R.graph minus θ t q
  /-- The phases are the original phases in the normal labels. -/
  phases : ∀ (σ : Sign) (q : Event) (θ : Sphere),
    X.T.u σ (q.1,q.2,θ) = X.record.datum.R.phases.u σ (X.record.product q,θ)
  /-- They are ordered: `Tu_- > 0 > Tu_+`. -/
  ordered : ∀ q : Event, q.1 ∈ Icc 0 X.S → ∀ θ : Sphere,
    0 < X.T.slab.rate q (fun q => X.T.u minus (q.1,q.2,θ)) ∧
      X.T.slab.rate q (fun q => X.T.u plus (q.1,q.2,θ)) < 0
  /-- The traces are `U(x,ω)` and `-U(x,-ω)`, also at cap size zero. -/
  caps : ∀ (x : Space) (θ : Sphere), X.T.u minus (0,x,θ) = X.record.datum.U (x,θ) ∧
    X.T.u plus (0,x,θ) = -X.record.datum.U (x,-θ)
  /-- Both increasing branches `u_-(t,x,ω)` and `-u_+(t,x,-ω)` are the phase `u_-`. -/
  branches : ∀ (σ : Sign) (q : Event), q.1 ∈ Icc 0 X.S → ∀ θ : Sphere,
    (increasing X.T σ).phase θ q = X.T.u minus (q.1,q.2,θ)
  /-- The curvature in `(T,∂_x)` is a real path in `H¹(dx)`. -/
  curvature : CurvaturePath X.record.datum.framed
  /-- Near every angle there are smooth oriented bases for the angular derivatives. -/
  frames : ∀ θ : Sphere, ∃ (O : Set Sphere) (e : ∀ ν : Sphere, AngularBasis ν), θ ∈ O ∧
    SmoothFrame O e ∧ ∀ ν ∈ O, 0 < planeSign X.record.datum.framed ν (e ν 0) (e ν 1)
  /-- On every physical section the graph chart gives global labels, smooth through both caps, with
  a finite comparison and the closed forms with the common blocks. -/
  sections : ∃ (D : ℝ) (hD : 1 ≤ D) (h : ∀ σ θ, (R.graphChart σ θ).Comparison D),
    ∀ (σ : Sign) (θ : Sphere) (c : ℝ),
      ContDiffOn ℝ ∞ (labelMetric (R.graphChart σ θ) c) (Icc (0:ℝ) X.S ×ˢ (univ : Set R₂)) ∧
        ∀ t (ht : t ∈ Icc 0 X.S), SectionForms C.toBaseChoices (R.graphChart σ θ) hD (h σ θ) c ht
  /-- If two caps meet a common macrocap, two angles in their union have distance at most
  `d₀+4c_*/√Λ`. The cap systems are those of the choices. -/
  macrocaps : ∀ (j : ℕ) (k : Fin C.cap.caps.K₀),
    ∀ ν ∈ (C.cap.system j).centres ((C.cap.system j).Ω k),
    ∀ ν' ∈ (C.cap.system j).centres ((C.cap.system j).Ω k),
    ∀ α ∈ (C.cap.system j).B ν ∪ (C.cap.system j).B ν',
    ∀ α' ∈ (C.cap.system j).B ν ∪ (C.cap.system j).B ν',
      ‖(α : Space) - α'‖ ≤ C.cap.caps.d₀ + 4 * (C.cap.caps.c / √(2^j : ℝ))

/-- The input in the bases of transported charts with the conclusions of
`st:fd152-4:prefix-inputs` has all these fields. -/
theorem preparedFields {b : CapBounds} {C : Choices p b} {μ : Multipliers C.low} {ε : ℝ}
    {N : Record.{u} μ ε} (h₁ : μ.d ≤ C.tolerance) (h₂ : N.q.η ≤ C.optical)
    (h₃ : N.q.β ≤ C.energy) (R : Charts N) {K : ℝ} (hR : PrefixConclusions R K) :
    PreparedFields (C := C) (input (C := C.toBaseChoices) R h₁ h₂ h₃) R K where
  charts := hR
  plane := input_plane R h₁ h₂ h₃ hR.bases
  graphs θ t ht q := by
    have h := (hR.reflected R (-θ) (hR.bases (-θ)) t ht).2 q
    rwa [neg_neg] at h
  phases _ _ _ := rfl
  ordered q hq θ := by
    have h (σ : Sign) := rate_sign N.datum.geometry.transported σ hq θ
    refine ⟨?_,?_⟩
    · refine lt_of_lt_of_eq (h minus).2 ((h minus).1.trans ?_).symm
      change -(-1:ℝ) * _ = _
      rw [neg_neg,one_mul]
    · refine lt_of_eq_of_lt ((h plus).1.trans ?_) (neg_neg_of_pos (h plus).2)
      change -(1:ℝ) * _ = _
      rw [neg_one_mul]
  caps x θ := by
    have h := (input (C := C.toBaseChoices) R h₁ h₂ h₃).caps x θ
    exact ⟨h.1,h.2.1⟩
  branches σ _ hq θ := (input (C := C.toBaseChoices) R h₁ h₂ h₃).increasing_eq σ hq θ
  curvature := N.datum.curvature_path
  frames := exists_orientedFrame _
  sections := by
    obtain ⟨D,hD⟩ := R.comparison
    exact ⟨D,hD.one,hD.graph,fun σ θ c => ⟨labelMetric_smooth _ c,fun _ ht =>
      sectionForms C.toBaseChoices _ hD.one (hD.graph σ θ) c ht⟩⟩
  macrocaps j _ _ hν _ hν' _ hα _ hα' := (C.cap.system j).macrocap_le hν hν' hα hα'

/-- **Lemma** `st:fd180-5:prepared`. The choices `C` contain the radial choices of (3) and the cap
parameters and systems of (4), and the preparation, the exterior witnesses and the low bounds of the
normal record. The number `a_q` has the property of `st:fd152-4:prefix-inputs` for this preparation.
For all multipliers and every normal record `N` with `d_*` within its tolerance, `η = C₀Mε` and
`M²ε` within the optical and energy ranges and `η ≤ a_q`, there is a selected input whose record is
`N`. It has transported charts with the prescribed round bases and all fields above. -/
theorem prepared_input {b : CapBounds} (C : Choices p b) {aq : ℝ}
    (ha : QualitativeGuarantee.{u} C.low.choices aq) {μ : Multipliers C.low} {ε : ℝ}
    (N : Record.{u} μ ε) (hd : μ.d ≤ C.tolerance) (hη : N.q.η ≤ C.optical)
    (hβ : N.q.β ≤ C.energy) (hq : N.q.η ≤ aq)
    (round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ) :
    ∃ (X : Input.{u} C μ ε) (K : ℝ) (R : Charts X.record), X.record = N ∧ R.round = round ∧
      PreparedFields X R K := by
  obtain ⟨K,R,hr,hR⟩ := ha N.datum N.unit hq N.exteriorData (lapse_path N) round
  exact ⟨input (C := C.toBaseChoices) R hd hη hβ,K,R,rfl,hr,preparedFields hd hη hβ R hR⟩

/-- The same statement with the number `a_q ∈ (0,1]` of `st:fd152-4:prefix-inputs`, chosen for the
preparation before the multipliers and the product. -/
theorem exists_prepared_input {b : CapBounds} (C : Choices p b) : ∃ aq : ℝ, 0 < aq ∧ aq ≤ 1 ∧
    ∀ {μ : Multipliers C.low} {ε : ℝ} (N : Record.{u} μ ε), μ.d ≤ C.tolerance →
      N.q.η ≤ C.optical → N.q.β ≤ C.energy → N.q.η ≤ aq →
        ∀ round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ,
          ∃ (X : Input.{u} C μ ε) (K : ℝ) (R : Charts X.record), X.record = N ∧
            R.round = round ∧ PreparedFields X R K := by
  obtain ⟨a,h₀,h₁,ha⟩ := exists_qualitative.{u} C.low.choices
  exact ⟨a,h₀,h₁,fun N hd hη hβ hq round => prepared_input C ha N hd hη hβ hq round⟩

end Curvature.LowReference.PreparedPrefix
