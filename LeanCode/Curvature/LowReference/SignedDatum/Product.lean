import Curvature.LowReference.Development.SlabPhases
import Curvature.LowReference.SignedDatum.Cuts
import Curvature.LowReference.SignedDatum.Input

/-!
# Provisional products

Second part of definition `st:fd180-6:datum`. A provisional product of a signed datum is a selected
product of the signed input on `[0,S]` with `0 < S ≤ 1`, the bootstrap bounds of the seven tried
quantities on every positive prefix and `D(s) ≤ d_*` on `[0,S]`. The thresholds and quantities are
defined for all reference labels. At zero the values are the instantaneous slice terms, with the
integrated terms, the scalar premise and D equal to zero.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.Selected

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Harmonic (X)
open Initial.Annulus (Parameters)
open Strategy (InitialPair Phases ReferenceLabel ReferenceSlab Slab)
open Strategy.Label
open Terminal (InputChoices PreparedInput)

universe u

section Values

variable {S : Slab.{u}} (Q : Phases S) {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ)

/-- The quantities `Φ_j(s)` for `0 < s` and all reference labels, with the fixed faces of Q. -/
def referenceValue : ReferenceLabel → ℝ≥0∞
  | none => (S.restrict h₀ hs).sourceNorm
  | some j => S.Φ Q.fixed j h₀ hs

/-- On a reference slab these are the quantities of `st:low-reference:bootstrap`. -/
theorem referenceValue_eq {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {C_I ε : ℝ} (R : ReferenceSlab.{u} A C_I ε) (h₀ : 0 < s) (hs : s ≤ R.S.τ)
    (j : ReferenceLabel) : referenceValue R.phases h₀ hs j = R.Φ h₀ hs j := by
  cases j <;> rfl

open Classical in
/-- The quantities at every time. At zero they are the instantaneous slice terms, with the
integrated terms and the scalar premise equal to zero. -/
def slabValue (s : ℝ) (j : ReferenceLabel) : ℝ≥0∞ :=
  if h : 0 < s ∧ s ≤ S.τ then referenceValue Q h.1 h.2 j else
    if j ∈ ReferenceLabel.trial then TimeWindow.trialValue Q 0 j else 0

theorem slabValue_eq (j : ReferenceLabel) : slabValue Q s j = referenceValue Q h₀ hs j :=
  dif_pos ⟨h₀,hs⟩

/-- At zero only the slice terms of the labels 1, 3 and 4 remain. -/
theorem slabValue_zero : slabValue Q 0 (some b1) = S.slice 2 (S.len S.R) 0 ∧
    slabValue Q 0 (some b3) = S.slice 2 (S.len S.A) 0 + S.slice 2 (S.len (S.full S.A)) 0 ∧
    slabValue Q 0 (some b4) = S.slice 4 (S.len S.A₀) 0 + S.slice 2 (S.len (S.grad S.A₀)) 0 +
      S.slice 3 (S.len (S.grad S.A₀)) 0 + S.slice (3 / 2) (S.len (S.grad (S.grad S.A₀))) 0 ∧
    slabValue Q 0 (some b2) = 0 ∧ slabValue Q 0 (some b8') = 0 ∧ slabValue Q 0 (some b11) = 0 ∧
    slabValue Q 0 none = 0 ∧ ∀ j ∈ ReferenceLabel.outputs, slabValue Q 0 j = 0 := by
  have h (j : ReferenceLabel) (hj : j ∈ ReferenceLabel.trial) :
      slabValue Q 0 j = TimeWindow.trialValue Q 0 j :=
    (dif_neg fun h => h.1.false).trans (if_pos hj)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := TimeWindow.trialValue_zero Q
  refine ⟨(h _ (by decide)).trans h₁,(h _ (by decide)).trans h₃,(h _ (by decide)).trans h₄,
    (h _ (by decide)).trans h₂,(h _ (by decide)).trans h₅,(h _ (by decide)).trans h₆,
    (h _ (by decide)).trans h₇,fun j hj => ?_⟩
  have hn : ∀ j ∈ ReferenceLabel.outputs, j ∉ ReferenceLabel.trial := by decide
  exact (dif_neg fun h => h.1.false).trans (if_neg (hn j hj))

end Values

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p}

namespace SelectedProduct

variable {N : BufferNumbers} {D : PreparedInput P} {a : ℝ} (R : SelectedProduct.{u} N D a)

/-- The signed phases of the product on its spacetime. -/
def spacePhases : Phases R.slab := slabPhases R.framed R.phases

/-- The quantity `D(s) = sup_x ∫₀ˢ n|k|_{g(t)} dt`. -/
def distortion (s : ℝ) : ℝ≥0∞ :=
  ⨆ x : X, ∫⁻ t in Icc 0 s, ENNReal.ofReal (LeafHessian.slabRate R.product.product t x)

/-- The conditions of a provisional product: `S ≤ 1`, the bounds of the tried quantities with the
scalar realization at `(M,ε)` on every positive prefix, and `D(s) ≤ d_*` on `[0,S]`. -/
structure Provisional (M ε d : ℝ) : Prop where
  time : a ≤ 1
  bootstrap : ∀ s (h₀ : 0 < s) (hs : s ≤ a), ∀ j ∈ ReferenceLabel.trial,
    referenceValue R.spacePhases h₀ hs j ≤ ENNReal.ofReal (ReferenceLabel.bound M ε j)
  shear : ∀ s ∈ Icc 0 a, R.distortion s ≤ ENNReal.ofReal d

theorem distortion_zero : R.distortion 0 = 0 := by
  refine le_antisymm (iSup_le fun x => ?_) zero_le
  rw [Icc_self,Measure.restrict_singleton,Real.volume_singleton,zero_smul,lintegral_zero_measure]

/-- The scalar realization at `(M,ε)`: the estimate of `A∂φ` with `β = M²ε` holds for every smooth
scalar on every positive prefix. -/
theorem Provisional.scalar {R : SelectedProduct.{u} N D a} {M ε d : ℝ} (h : R.Provisional M ε d)
    (hM : 0 < M) (hε : 0 < ε) {s : ℝ} (h₀ : 0 < s) (hs : s ≤ a)
    {φ : (R.slab.restrict h₀ hs).M → ℝ} (hφ : SmoothScalar (𝓡∂ 4) φ) :
    eLpNorm ((R.slab.restrict h₀ hs).len ((R.slab.restrict h₀ hs).transportScalar φ)) 2
      (R.slab.restrict h₀ hs).dM ≤ ENNReal.ofReal (M ^ 2 * ε) *
        ((R.spacePhases.fixed s h₀ hs).angular φ + (R.spacePhases.fixed s h₀ hs).energy φ) :=
  Slab.scalarConstant_extended (b := (M ^ 2 * ε).toNNReal)
    (Real.toNNReal_pos.mpr (mul_pos (pow_pos hM 2) hε))
    (h.bootstrap s h₀ hs (some b8') (by decide)) hφ

end SelectedProduct

namespace SignedDatum

variable {q : SignedNumbers} (Y : SignedDatum A q)

/-- The physical alternative of `st:low-reference:setting` for the signed input, with its cutoff and
the annulus witnesses of the parameters. -/
def pair (h : Y.Prepared P) : InitialPair A := .physical p (Y.prepared h).input

/-- Its initial pair is the normalized cap `(g_o(4x),4qk_o(4x))`. -/
theorem pair_fields (h : Y.Prepared P) :
    (Y.pair h).g = Y.capMetric ∧ (Y.pair h).k = Y.capSecond := (Y.prepared_pair h).2.1

/-- **Definition** `st:fd180-6:datum`, second part. A provisional product of a signed datum on
`[0,S]`. Existence is separate from the datum: the size condition of the preparation is `h`. -/
structure ProvisionalProduct (h : Y.Prepared P) (S : ℝ) where
  product : SelectedProduct.{u} q.buffer (Y.prepared h) S
  provisional : product.Provisional q.M Y.ε q.d

end SignedDatum

end Curvature.LowReference.Selected
