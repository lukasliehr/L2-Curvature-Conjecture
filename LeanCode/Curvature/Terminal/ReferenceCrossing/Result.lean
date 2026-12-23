import Curvature.Coulomb.Restart.Overlap.Crossing
import Curvature.Terminal.InitialEnd
import Curvature.Terminal.ReferenceCrossing.Assemble
import Curvature.Terminal.ReferenceCrossing.Cut
import Curvature.Terminal.ReferenceCrossing.Old
import Curvature.Terminal.ReferenceCrossing.Record
import Curvature.Terminal.RestartFamily.Result

/-!
# Crossing the supremum of compact reference intervals

Lemma `st:a20-reference-supplier:crossing`. Every `d ∈ 𝓑 ⊆ (0,1]` has a selected product on `[0,d]`
with the bounds `Λ, K, C_Φ, H, B_j, m` at the times before d, and m is at most the threshold
`m_fr(C_S,K_fr)` with `C_S = max(1,(4/√3)(2Λ)^{3/2})` and `K_fr = 2K`. Then there is a selected
product on `[0,c]` with `sup 𝓑 < c ≤ 3/2`, and on `[0,T]` it agrees with one of these products for
some `T ∈ 𝓑`. The width ρ is chosen before T and before the old product.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.ReferenceCrossing

open Initial.Annulus (Parameters)
open LowReference.Selected (Agrees BufferNumbers SelectedProduct comparisonPrefix phasePrefix)
open Weighted (MemWeighted exterior)

universe u

variable {c₀ : Extension.Classical.Choices} {A : Extension.Classical.Setup c₀} {q : Parameters A}
    {P : InputChoices q} {N : BufferNumbers}

/-- The end chart of the prepared pair has the metric decay of the restart. -/
theorem prepared_metric (D : PreparedInput P) :
    MemWeighted (exterior D.coordinates.endData.R) 2 (-1/2)
      (WaveAtlas.deviation D.coordinates.endData.Φ D.space.datum.g) := by
  change MemWeighted (exterior 1) 2 (-1/2)
    (WaveAtlas.deviation D.coordinates.endChart.chart D.space.datum.g)
  rw [WaveAtlas.deviation_eq]
  exact D.coordinates.endChart_decays.1

/-- The end chart of the prepared pair has the decay of the second form of the restart. -/
theorem prepared_second (D : PreparedInput P) :
    MemWeighted (exterior D.coordinates.endData.R) 1 (-3/2)
      (WaveAtlas.array D.coordinates.endData.Φ D.space.datum.k) := by
  change MemWeighted (exterior 1) 1 (-3/2)
    (WaveAtlas.array D.coordinates.endChart.chart D.space.datum.k)
  rw [WaveAtlas.array_eq]
  exact D.coordinates.endChart_decays.2

/-- **Lemma** `st:a20-reference-supplier:crossing`. -/
theorem reference_crossing (D : PreparedInput P) {Λ K Cφ H m : ℝ} {B : ℕ → ℝ} (hΛ : 1 ≤ Λ)
    (hK : 1 ≤ K) (hφ : 1 ≤ Cφ) (hH : 0 ≤ H) (hB : ∀ j, 0 ≤ B j) (hm₀ : 0 ≤ m)
    (hm : m ≤ Coulomb.Overlap.frameMass (max 1 (4/√3 * (2*Λ)^(3/2:ℝ))) (2*K))
    {𝓑 : Set ℝ} (hne : 𝓑.Nonempty) (h₁ : 𝓑 ⊆ Ioc 0 1)
    (h : ∀ d ∈ 𝓑, ∃ R : SelectedProduct.{u} N D d, Crossable R Λ K Cφ H m B) :
    ∃ T ∈ 𝓑, ∃ (R : SelectedProduct.{u} N D T) (c : ℝ) (R' : SelectedProduct.{u} N D c),
      Crossable R Λ K Cφ H m B ∧ sSup 𝓑 < c ∧ c ≤ 3/2 ∧ Agrees R R' T := by
  have hbd : BddAbove 𝓑 := ⟨1,fun d hd => (h₁ hd).2⟩
  have hb₁ : sSup 𝓑 ≤ 1 := csSup_le hne fun d hd => (h₁ hd).2
  -- the physical extension and one coefficient record past the supremum
  obtain ⟨Δ,Y,κ,B',hΔ,-,hκ,hB',hY,-⟩ := RestartFamily.continued.{0,0,0,u,u} D.coordinates.endData
    (prepared_metric D) (prepared_second D) (fun d hd => (h₁ hd).1) hne hbd hH hB
    fun d hd => (h d hd).elim fun R hR => ⟨memberOf R,hR.bounded⟩
  have hP (s : Y.J) : (Y.dev.datum s).P 1 < ⊤ := ((hY s).2 1).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨r,hr,hrΔ,w,hwS,hwK,W⟩ :=
    long_record Y hΛ hK hne h₁ h (by linarith) hκ hB' hY
  have hrΔ' : r ≤ (sSup 𝓑 + 2*Δ - sSup 𝓑)/4 := hrΔ.trans (min_le_left _ _)
  -- the width, before the old product
  obtain ⟨ρ,hρ,hρr,C',-,hcross⟩ := CrossingFields.crossing_product D hr W hφ
  have hρ₁ : ρ ≤ 1/2 := hρr.trans (min_le_left _ _)
  have hρ₂ : ρ ≤ r := hρr.trans (min_le_right _ _)
  obtain ⟨T,hT,hTb⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup 𝓑) hρ)
  obtain ⟨R,hR⟩ := h T hT
  have hT₀ : T ∈ Ioc 0 (sSup 𝓑) := ⟨(h₁ hT).1,le_csSup hbd hT⟩
  have hTc : T ≤ sSup 𝓑 + 2*Δ := by linarith [hT₀.2]
  have hm' : √2*m ≤ Coulomb.Overlap.crossingTolerance w.C_S w.K := by
    rw [hwS,hwK]
    exact (Coulomb.Overlap.fermi_crossing (le_max_left _ _) (by linarith)).2.2 m hm₀ hm
  -- the extended frame and phases and the admissible cut
  obtain ⟨E,Q,k,hn,hg,hQ,he,hu,-⟩ := hcross T hT₀ R.product.frame R.phases.u m hm'
    (old_product Y hP R hTc W hR) R.start_phase
  have hTρ : T ≤ T + ρ := le_add_of_nonneg_right hρ.le
  obtain ⟨S,W',p⟩ := framed_cut Y W (by linarith) (add_pos hT₀.1 hρ)
    (add_le_add hT₀.2 hρ₂) E (fun z _ => congrFun hn z) (fun z _ => congrFun hg z) k
  -- the old product is the prefix up to its closed last cap
  have hs : Optical.Lapse.slab T ⊆ Optical.Lapse.slab (T + ρ) :=
    Strategy.Provisional.slab_subset hTρ
  have hR₀ := record_match Y hP R hTc W
  have p' : Coulomb.TimeRecord.Prefix S.framed.product R.product :=
    closed_prefix _ _ hTρ
      (fun z hz => (hR₀.1 hz).trans ((p.n (hs hz)).trans (congrFun hn z)).symm)
      (fun z hz => (hR₀.2 hz).trans ((p.g (hs hz)).trans (congrFun hg z)).symm)
      fun z hz => (p.frame ⟨⟨hz.1,hz.2.le.trans hTρ⟩,mem_univ _⟩).trans (he z hz)
  obtain ⟨R',hR'⟩ := extend_selected R S W' (phasePrefix p Q) (comparisonPrefix p hQ) p'
    (closed_phases (phasePrefix p Q) R.phases hTρ hu)
  exact ⟨T,hT,R,T + ρ,R',hR,by linarith,by linarith [hT₀.2],hR'⟩

end Curvature.Terminal.ReferenceCrossing
