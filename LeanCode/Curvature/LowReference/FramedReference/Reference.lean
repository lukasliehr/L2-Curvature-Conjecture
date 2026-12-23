import Curvature.LowReference.FramedReference.Initial
import Curvature.LowReference.SignedDatum.Product

/-!
# The reference slab of a selected product

First part of `st:a30-framed-reference:windows`. A selected product on `[0,a]` with `a ≤ 1` and
`C_buf d ≤ ε ≤ 1` is a reference slab of size ε in the physical normalization, with the constant
`C_I = C_buf`. Its labels are those of the product, its seed is `-U(x,-ω)` and its phases are those
of the product on the spacetime.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.Selected

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Angular (Sphere)
open FramedReference (initial_frame instantaneous_le)
open Harmonic (X)
open Initial.Annulus (Parameters)
open Optical.NormalData (minus plus)
open RicciCoordinates (form)
open Strategy (InitialPair Pair Phases ReferenceSlab Slab)
open Terminal (InputChoices PreparedInput)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p}

/-- The forms of the physical pair are those of its Cartesian entries. -/
theorem physical_forms (D : PreparedInput P) (x : X) :
    D.metric x = form (D.input.h x) ∧ D.second x = form (D.input.l x) := by
  constructor
  · rw [D.input.h_eq]
    rfl
  · rw [D.input.l_eq]
    rfl

/-- The instantaneous sum of the quantities (B1), (B3) and (B4) at zero. -/
def instantaneousSum {S : Slab.{u}} (Q : Phases S) : ℝ≥0∞ :=
  slabValue Q 0 (some .b1) + slabValue Q 0 (some .b3) + slabValue Q 0 (some .b4)

theorem instantaneousSum_le {S : Slab.{u}} (Q : Phases S) (B : Fin 3 × Pair → S.M → ℝ) :
    instantaneousSum Q ≤ initialSum S B := by
  obtain ⟨h₁,h₃,h₄,-⟩ := slabValue_zero Q
  rw [instantaneousSum,h₁,h₃,h₄]
  exact instantaneous_le

namespace SelectedProduct

variable {N : BufferNumbers} {D : PreparedInput P} {a : ℝ} (R : SelectedProduct.{u} N D a)

/-- The coefficient bounds of the product in the labels. -/
theorem bounds : ∃ Λ ν : ℝ, CoefficientBounds 0 a Λ ν R.product.leafMetric
    (fun s x => R.product.n (s,x)) (framedSecond R.product) := by
  obtain ⟨Λ,ν,h⟩ := R.coefficients
  exact ⟨Λ,ν,((crossing_framed R.positive R.development R.framed.smooth R.framed.frame
    R.framed.orthonormal R.framed.first R.framed.smooth_frame).mp h).2.2.2⟩

theorem lapse_le (q : R.M) : R.slab.n q ≤ 1 := by
  obtain ⟨Λ,ν,h⟩ := R.bounds
  obtain ⟨hq,he⟩ := R.product_identities.1 q
  have h₁ : R.product.n (R.t q,R.labelMap q) ≤ 1 := (h.lapse _ hq _).2
  have h₂ : R.product.n (R.t q,R.labelMap q) = R.slab.n q := congrArg R.slab.n he
  exact h₂ ▸ h₁

theorem start_point (x : X) : R.F (0,x) = (R.label x).val := by
  obtain ⟨-,-,h₁,-,h₂,h₃⟩ := R.product_identities
  exact (h₁ _ x).symm.trans ((congrArg Subtype.val (h₂ x)).trans
    ((h₃ x).trans (R.label_val x).symm))

/-- In the labels the initial pair is `(g_o(4x),4k_o(4x))`. -/
theorem label_fields (x : X) :
    inducedField S₃ S₃ R.label (R.slab.h R.slab.zero) x = form (D.input.h x) ∧
      inducedField S₃ S₃ R.label (R.slab.k R.slab.zero) x = form (D.input.l x) := by
  have he : (R.label : X → R.slab.Leaf R.slab.zero) = R.development.initialMap :=
    funext fun x => Subtype.ext ((R.label_val x).trans (R.development.initial x).symm)
  obtain ⟨h₁,h₂⟩ := R.leaf_tensors.2
  obtain ⟨h₃,h₄⟩ := physical_forms D x
  rw [he]
  exact ⟨(congrFun h₁ x).trans h₃,(congrFun h₂ x).trans h₄⟩

/-- The initial values of the phases on the spacetime. -/
theorem space_values (y : R.slab.Leaf R.slab.zero) (θ : Sphere) :
    R.spacePhases.u plus (y.val,θ) = -D.U (R.label.symm y,-θ) ∧
      R.spacePhases.u minus (y.val,θ) = D.U (R.label.symm y,θ) := by
  have hy : R.F (0,R.label.symm y) = y.val :=
    (R.start_point _).trans (congrArg Subtype.val (R.label.apply_symm_apply y))
  have h (σ) := slabPhases_labels R.framed R.phases σ (z := (0,R.label.symm y))
    ⟨left_mem_Icc.mpr R.positive.le,mem_univ _⟩ θ
  rw [hy] at h
  exact ⟨(h plus).trans (R.initial_values _ θ).2,(h minus).trans (R.initial_values _ θ).1⟩

/-- **Lemma** `st:a30-framed-reference:windows`, first part. A selected product on `[0,a]`, `a ≤ 1`,
with `C_buf d ≤ ε ≤ 1` is a reference slab in the physical normalization with `C_I = C_buf`. -/
def reference (ha : a ≤ 1) {ε : ℝ} (hε : ε ∈ Ioc (0:ℝ) 1) (h : N.Cbuf * D.d ≤ ε) :
    ReferenceSlab.{u} A N.Cbuf ε where
  S := R.slab
  small :=
    { constant := N.one_le
      size := hε
      time := ha
      connected := (R.data ε hε h).choose
      data := (R.data ε hε h).choose_spec
      coulomb := R.framed.coulomb
      initial := ⟨a,⟨R.positive,le_rfl⟩,R.B,_,_,initial_frame R.potential (R.initial.trans
        (ENNReal.ofReal_le_ofReal (h.trans (le_mul_of_one_le_left hε.1.le N.one_le))))⟩ }
  lapse_le := R.lapse_le
  label := R.label
  pair := .physical p D.input
  metric x := (R.label_fields x).1
  second x := (R.label_fields x).2
  seed w := -D.U (R.label.symm w.1,-w.2)
  smooth_seed := (D.U_smooth.comp ((R.label.symm.contMDiff.comp contMDiff_fst).prodMk
    (contMDiff_neg_sphere.comp contMDiff_snd))).neg
  phases := R.spacePhases
  plus y θ := (R.space_values y θ).1
  minus y θ := (R.space_values y θ).2.trans (by rw [neg_neg,neg_neg])

/-- The instantaneous sum of (B1), (B3) and (B4) at zero is at most `C_buf d`. -/
theorem instantaneous : instantaneousSum R.spacePhases ≤ ENNReal.ofReal (N.Cbuf * D.d) :=
  (instantaneousSum_le R.spacePhases R.B).trans R.initial

end SelectedProduct

end Curvature.LowReference.Selected
