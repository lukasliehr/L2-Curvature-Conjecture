import Curvature.LowReference.SignedInput.Result
import Curvature.Terminal.ReferenceCrossing.Closed
import Curvature.Terminal.ReferenceCrossing.Result
import Curvature.Terminal.ReferenceCrossing.Uniform

/-!
# The extension past the unit interval

For `st:fd180-6:attain`, step 3. Let Y be a signed datum of a numerical record. Suppose that every
provisional product for Y, of any length `0 < S ≤ 1`, has the half bounds of all reference
quantities and of D at S and the bounds `‖k(t)‖_{L^∞(Σ_t)} ≤ H` and `P_j(Σ_t) ≤ B_j` for `t < S`.
Let 𝓑 be the set of lengths in `(0,1]` of the selected products in a fixed universe. By step 2
all these products are provisional, so `st:a20-reference-supplier:crossing` applies with
`Λ = C_Φ = 2` and `K = C_L`, where `m ≤ L ≤ m_fr`. It gives a selected product that is longer than
`sup 𝓑`. Its length exceeds one, and step 2 applies to its restriction to `[0,1]`.

`attain_from` has two hypotheses, the nonemptiness of 𝓑 and the comparison two of the slice charts.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Terminal.ReferenceCrossing

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Initial.Annulus (Parameters)
open LowReference.Selected (SelectedProduct SignedDatum SignedNumbers referenceValue)
open NormalRecord (NumericalRecord UnitPreparation)
open Restart.GraphSlab (interval)
open Strategy (ReferenceLabel)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The hypotheses of `st:fd180-6:attain` on one provisional product V on `[0,S]`. The sizes of the
leaves are the ones of `st:fm198-1:physical-data`(2). -/
structure Improved {P : InputChoices p} {q : SignedNumbers} {Y : SignedDatum A q}
    {hY : Y.Prepared P} {S : ℝ} (V : Y.ProvisionalProduct.{u} hY S) (H : ℝ) (B : ℕ → ℝ) :
    Prop where
  /-- `Φ_i(S) ≤ b_i/2` for `i ∈ J_ref`. -/
  values : ∀ j ∈ ReferenceLabel.all,
    referenceValue V.product.spacePhases V.product.positive le_rfl j ≤
      ENNReal.ofReal (ReferenceLabel.bound q.M Y.ε j / 2)
  /-- `D(S) ≤ d_*/2`. -/
  distortion : V.product.distortion S ≤ ENNReal.ofReal (q.d / 2)
  /-- `‖k(t)‖_{L^∞(Σ_t)} ≤ H` for `0 ≤ t < S`. -/
  second :
    letI : MeasurableSpace V.product.M := borel V.product.M
    haveI : BorelSpace V.product.M := ⟨rfl⟩
    ∀ s : interval V.product.positive, s.val < S →
      eLpNorm (V.product.development.secondLength s) ⊤ (V.product.development.volume s) ≤
        ENNReal.ofReal H
  /-- `P_j(Σ_t) ≤ B_j` for `0 ≤ t < S` and `j ≥ 0`. -/
  sizes : ∀ s : interval V.product.positive, s.val < S → ∀ j,
    V.product.development.leafSize s j ≤ ENNReal.ofReal (B j)

variable {P : UnitPreparation.{u} p} (R : NumericalRecord P) (Y : SignedDatum A R.signedNumbers)
    (hY : Y.Prepared P.common.cap.input) {H : ℝ} {B : ℕ → ℝ}
    (h : ∀ {S : ℝ} (V : Y.ProvisionalProduct.{u} hY S), Improved V H B)
include h

/-- Step 2 at a numerical record. Every selected product of length at most one is provisional and
has the half bounds on all prefixes, including zero and the last time. -/
theorem unit_bootstrap {S : ℝ}
    (V : SelectedProduct.{u} P.common.cap.buffer (Y.prepared hY) S) (hS : S ≤ 1) :
    V.Provisional R.M Y.ε R.d ∧ ∀ r ∈ Icc 0 S, HalfBounds V R.M Y.ε R.d r := by
  obtain ⟨⟨hε₀,hε₁,-⟩,-⟩ := R.datum_tests Y
  have hM : 4 ≤ R.M := by
    linarith [(P.le_M R.endpoint).1,P.common.cap.buffer.one_le]
  refine closed_bootstrap V hS ⟨hε₀,hε₁⟩ (Y.buffer_le hY) hM R.scaled.distortion.1 ?_
  intro r h₀ hr W hW
  have H := h (⟨W,hW⟩ : Y.ProvisionalProduct.{u} hY r)
  exact ⟨H.values,H.distortion⟩

/-- Step 3, given the comparison two of the slice charts of every provisional product and one
selected product of length at most one. The length of the longer product is at most `3/2`. -/
theorem attain_from (hc : ∀ {S : ℝ} (V : Y.ProvisionalProduct.{u} hY S),
      SliceCharts (R.admissible.normalRecord (R.datum_tests Y).2.2.1 V))
    (hne : ∃ S : ℝ, S ≤ 1 ∧
      Nonempty (SelectedProduct.{u} P.common.cap.buffer (Y.prepared hY) S))
    (hH : 0 ≤ H) (hB : ∀ j, 0 ≤ B j) :
    ∃ (T : ℝ) (V : SelectedProduct.{u} P.common.cap.buffer (Y.prepared hY) T) (h₁ : 1 < T),
      T ≤ 3/2 ∧ (V.restrict one_pos h₁.le).Provisional R.M Y.ε R.d ∧
        ∀ r ∈ Icc 0 1, HalfBounds (V.restrict one_pos h₁.le) R.M Y.ε R.d r := by
  have hδ := (R.datum_tests Y).2.2.1
  obtain ⟨hm₀,hmL⟩ := (R.datum_tests Y).2.1
  obtain ⟨⟨hL₀,hL₁⟩,hL₂,-⟩ := R.scaled.L_mem
  let 𝓑 : Set ℝ := {S | S ∈ Ioc 0 1 ∧
    Nonempty (SelectedProduct.{u} P.common.cap.buffer (Y.prepared hY) S)}
  have h𝓑 : 𝓑 ⊆ Ioc 0 1 := fun _ hS => hS.1
  have hm : Y.m ≤ Coulomb.Overlap.frameMass (max 1 (4/√3 * (2*2)^(3/2:ℝ)))
      (2 * P.common.low.exterior.C) := by
    rw [show (2*2:ℝ) = 4 by norm_num]
    exact hmL.trans hL₂
  have hne' : 𝓑.Nonempty := by
    obtain ⟨S,hS,⟨V⟩⟩ := hne
    exact ⟨S,⟨V.positive,hS⟩,⟨V⟩⟩
  have key : ∀ S ∈ 𝓑, ∃ V : SelectedProduct.{u} P.common.cap.buffer (Y.prepared hY) S,
      Crossable V 2 P.common.low.exterior.C 2 H Y.m B := fun S ⟨hS,⟨V⟩⟩ => by
    let W : Y.ProvisionalProduct.{u} hY S := ⟨V,(unit_bootstrap R Y hY h V hS.2).1⟩
    refine ⟨V,provisional_crossable R.admissible hδ W (hc W) (hmL.trans hL₁) fun s hs => ⟨?_,?_⟩⟩
    · letI : MeasurableSpace V.M := borel V.M
      haveI : BorelSpace V.M := ⟨rfl⟩
      exact (Entry.leaf_sup V.development s).symm.trans_le ((h W).second s hs)
    · exact (h W).sizes s hs
  obtain ⟨T,-,-,b,V,-,hb,hb',-⟩ := reference_crossing (Y.prepared hY) one_le_two
    P.common.low.exterior.one_le_C one_le_two hH hB hm₀.le hm
    hne' h𝓑 key
  have h₁ : 1 < b := by
    by_contra hn
    have hb₀ : b ∈ 𝓑 := ⟨⟨V.positive,not_lt.mp hn⟩,⟨V⟩⟩
    exact (le_csSup ⟨1,fun S hS => (h𝓑 hS).2⟩ hb₀).not_gt hb
  exact ⟨b,V,h₁,hb',unit_bootstrap R Y hY h (V.restrict one_pos h₁.le) le_rfl⟩

end Curvature.Terminal.ReferenceCrossing
