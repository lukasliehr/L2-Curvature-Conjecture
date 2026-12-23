import Curvature.LowReference.NormalLabels.Waves
import Curvature.Terminal.ReferenceCrossing.Attain

/-!
# A closed unit interval with a buffer

Lemma `st:fd180-6:attain`. Fix a numerical record and one signed datum Y at its scales. Suppose
there are finite `H, B_j ≥ 0`, allowed to depend on Y, such that every provisional product for Y, of
any length `0 < S ≤ 1`, satisfies `Φ_i(S) ≤ b_i/2` for `i ∈ J_ref`, `D(S) ≤ d_*/2`, and
`‖k(t)‖_{L^∞(Σ_t)} ≤ H`, `P_j(Σ_t) ≤ B_j` for `0 ≤ t < S`. Then there is a selected product on
`[0,T]` with `1 < T ≤ 2`. Its restriction to `[0,1]` is provisional and has the half bounds on
every prefix, including zero and one. Size zero is included.

The initial guarantee of the record gives the first selected product. The comparison two of the
slice charts is the one of `st:fd180-5:labels`. The selected products have their spacetime in the
universe of the initial guarantee.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Terminal.ReferenceCrossing

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Initial.Annulus (Parameters)
open LowReference.Selected (SelectedProduct SignedDatum)
open NormalRecord (NumericalRecord PrefixParameters UnitPreparation)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The comparison two of the slice charts of every provisional product. -/
theorem provisional_slices {V : PrefixParameters p} (h : V.Admissible.{u}) {η₀ : ℝ}
    {hη : η₀ ∈ Ioc (0:ℝ) 1} {Y : SignedDatum A (h.signedNumbers hη)}
    (hδ : max Y.η Y.β ≤ V.δpre) {hY : Y.Prepared V.common.cap.input} {S : ℝ}
    (R : Y.ProvisionalProduct.{u} hY S) : SliceCharts (h.normalRecord hδ R) := by
  intro σ θ t ht
  have hs := (h.normal_geometry hδ R).sizes
  have hδ' : max (h.normalRecord hδ R).q.η (h.normalRecord hδ R).q.β ≤ V.δpre := by
    rw [hs.2.2.2.1,hs.2.2.2.2]
    exact hδ
  obtain ⟨e,h₁,h₂,-⟩ := h.slice_chart (h.normalRecord hδ R) hδ' σ θ ht
  exact ⟨e,h₁,h₂⟩

/-- **Lemma** `st:fd180-6:attain`. -/
theorem closed_unit_interval {P : UnitPreparation.{0} p} (R : NumericalRecord P)
    (Y : SignedDatum A R.signedNumbers) (hY : Y.Prepared P.common.cap.input) {H : ℝ} {B : ℕ → ℝ}
    (hH : 0 ≤ H) (hB : ∀ j, 0 ≤ B j)
    (h : ∀ {S : ℝ} (V : Y.ProvisionalProduct.{0} hY S), Improved V H B) :
    ∃ (T : ℝ) (V : SelectedProduct.{0} P.common.cap.buffer (Y.prepared hY) T) (h₁ : 1 < T),
      T ≤ 2 ∧ (V.restrict one_pos h₁.le).Provisional R.M Y.ε R.d ∧
        ∀ r ∈ Icc 0 1, HalfBounds (V.restrict one_pos h₁.le) R.M Y.ε R.d r := by
  have hδ := (R.datum_tests Y).2.2.1
  obtain ⟨hd₁,hd₂⟩ := R.admissible.datum_buffer hδ
  obtain ⟨L,V₀,hL,-⟩ := P.initial (Y.prepared hY)
    ((Y.prepared_pair hY).2.2.1.trans_le (hd₁.trans hd₂))
  obtain ⟨T,V,h₁,hT,H⟩ := attain_from R Y hY h (fun V => provisional_slices R.admissible hδ V)
    ⟨L,hL,⟨V₀⟩⟩ hH hB
  exact ⟨T,V,h₁,hT.trans (by norm_num),H⟩

end Curvature.Terminal.ReferenceCrossing
