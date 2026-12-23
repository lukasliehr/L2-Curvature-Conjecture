import Curvature.Terminal.ReferenceCrossing.Matching

/-!
# One coefficient record past the supremum of the old times

For `st:a20-reference-supplier:crossing`, steps 1 and 2. Every time before the supremum b lies
before the endpoint of one of the old products. So the long development has the comparison Λ and the
Ricci bound K on `[0,b)`, in particular at time zero, and the coefficient lemma applies at the cut
b. As `Λ, K ≥ 1`, its slice constants are `C_S = max(1,(4/√3)(2Λ)^{3/2})` and `K_fr = 2K`.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.ReferenceCrossing

open Harmonic (X)
open Initial.Annulus (Parameters)
open LowReference.Selected (BufferNumbers SelectedProduct)
open Propagation (CutDevelopment)
open Restart.GraphSlab (interval lengthSup)

universe u v

/-- The slice constant `(4/√3)(2Λ)^{3/2}` is at least one. -/
theorem one_le_slice {Λ : ℝ} (hΛ : 1 ≤ Λ) : 1 ≤ 4/√3 * (2*Λ)^(3/2:ℝ) := by
  have h₁ : √3 ≤ 4 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  exact one_le_mul_of_one_le_of_one_le (by rwa [one_le_div (by positivity)])
    (Real.one_le_rpow (by linarith) (by norm_num))

variable {c₀ : Extension.Classical.Choices} {A : Extension.Classical.Setup c₀} {q : Parameters A}
    {P : InputChoices q} {N : BufferNumbers} {D : PreparedInput P} {c₁ : ℝ}
    (Y : CutDevelopment.{0,v} D.space.datum c₁) {Λ K Cφ H m κ : ℝ} {B B' : ℕ → ℝ} {𝓑 : Set ℝ}
include Y

/-- The comparison and the Ricci bound of the old products hold for the long development at all
times before the supremum of their endpoints. -/
theorem long_leaf (hne : 𝓑.Nonempty) (h₁ : 𝓑 ⊆ Ioc 0 1)
    (h : ∀ d ∈ 𝓑, ∃ R : SelectedProduct.{u} N D d, Crossable R Λ K Cφ H m B)
    (hc : sSup 𝓑 ≤ c₁) (hY : ∀ s : Y.J, (Y.dev.datum s).P 1 < ⊤) (s : Y.J) (hs : s.val < sSup 𝓑) :
    MetricWeights.Comparable (LowReference.chartMetric Y.dev D.coordinates.x s.val) Λ ∧
      Coulomb.IsRicci (Y.dev.datum s).metric K := by
  obtain ⟨d,hd,hsd⟩ := exists_lt_of_lt_csSup hne hs
  obtain ⟨R,hR⟩ := h d hd
  have hdc : d ≤ c₁ := (le_csSup ⟨1,fun e he => (h₁ he).2⟩ hd).trans hc
  have hs₀ : s.val ∈ Icc 0 d := ⟨Y.J.nonneg s.property,hsd.le⟩
  constructor
  · have h₂ : LowReference.chartMetric Y.dev D.coordinates.x s.val =
        R.product.leafMetric s.val :=
      (induced_refl _).trans (witness_match Y hY R hdc hs₀).1
    rw [h₂]
    exact hR.comparable s.val ⟨hs₀.1,hsd⟩
  · exact witness_ricci Y hY R hdc s ⟨s.val,hs₀⟩ rfl (hR.ricci ⟨s.val,hs₀⟩ hsd)

/-- **One record on `[0,b+r]`.** -/
theorem long_record (hΛ : 1 ≤ Λ) (hK : 1 ≤ K) (hne : 𝓑.Nonempty) (h₁ : 𝓑 ⊆ Ioc 0 1)
    (h : ∀ d ∈ 𝓑, ∃ R : SelectedProduct.{u} N D d, Crossable R Λ K Cφ H m B)
    (hc : sSup 𝓑 < c₁) (hκ : 0 ≤ κ) (hB' : ∀ j, 0 ≤ B' j)
    (hY : ∀ s : Y.J, lengthSup (Y.dev.datum s) ≤ ENNReal.ofReal κ ∧
      ∀ j, (Y.dev.datum s).P j ≤ ENNReal.ofReal (B' j)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ min ((c₁ - sSup 𝓑)/4) (1/4) ∧ ∃ w : WindowConstants,
      w.C_S = max 1 (4/√3 * (2*Λ)^(3/2:ℝ)) ∧ w.K = 2*K ∧
      CoefficientWindow D.coordinates Y.dev 0 (sSup 𝓑 + r) w := by
  obtain ⟨d,hd⟩ := hne
  have hb : 0 < sSup 𝓑 := (h₁ hd).1.trans_le (le_csSup ⟨1,fun e he => (h₁ he).2⟩ hd)
  obtain ⟨r,hr₀,hr₁,w,-,hw₂,hw₃,W,-⟩ := Entry.coefficients D.coordinates Y.dev Y.clock Y.admissible
    (b := sSup 𝓑) (c := c₁) (K₀ := κ) (l := Λ) (K := K) (B := B')
    (fun s hs => Y.carrier.ge (Ico_subset_Icc_self hs)) hκ hB'
    (fun s _ => (Entry.leaf_sup Y.dev s).trans_le (hY s).1) (fun s _ => (hY s).2) ⟨hb.le,hc⟩ hΛ
    (zero_lt_one.trans_le hK) (fun s hs => long_leaf Y ⟨d,hd⟩ h₁ h hc.le
      (fun s => ((hY s).2 1).trans_lt ENNReal.ofReal_lt_top) s
      (hs.elim (fun h => h.trans_lt hb) id))
  exact ⟨r,hr₀,hr₁,w,hw₂.trans (max_eq_right (one_le_slice hΛ)).symm,
    hw₃.trans (max_eq_right (by linarith)),W⟩

end Curvature.Terminal.ReferenceCrossing
