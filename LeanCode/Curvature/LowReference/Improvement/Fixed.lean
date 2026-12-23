import Curvature.LowReference.Improvement.Leaves
import Curvature.LowReference.Improvement.Products
import Curvature.LowReference.Improvement.Representation

/-!
# The quadratic arrays and the exponent seven

For step 2 of Lemma `st:fd180-2:uniform`. The fixed connection corollary is applied at `r = m` to
the atoms of the retained short datum and to the smooth entries of the potential with their paired
birth representations. The constant of the atom data is enlarged for this application only. The two
dual norms are the ones in (B9) and (B10), and they are at most `Cm²`. The norms in `L²_tL⁷` are
(B11) and (B12), and they are at most `Cm`.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.NormalRecord

open Initial.Annulus (Parameters)
open LowReference.Improvement
open Optical.Lapse (slab)
open Optical.NormalizedPhase.Interval
open ProductSlab (lift_incl openStrip openStrip_subset zeroCap)
open ProductSlab.FixedPhase (connectionConstant fixed_connection)
open Recovery.ForcingClasses (crossArray nullArray)
open Restart.Completed (ofFunction)
open Strategy (Pair)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

namespace Record

variable {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

/-- (B9) in the labels. -/
theorem null_quantity : N.datum.R.Φ N.length.1 le_rfl (some .b9) =
    eLpNorm (fun t => N.datum.framed.arrayDual t (nullArray N.datum.framed)) 2
      (volume.restrict (Icc 0 N.S)) :=
  (N.datum.R.S.Φ_b9 (𝒯 := N.datum.R.phases.fixed) N.length.1 le_rfl).trans
    (N.datum.R.S.null_dual_eq N.datum.R.label)

/-- (B10) in the labels. -/
theorem cross_quantity : N.datum.R.Φ N.length.1 le_rfl (some .b10) =
    eLpNorm (fun t => N.datum.framed.arrayDual t (crossArray N.datum.framed)) 2
      (volume.restrict (Icc 0 N.S)) :=
  (N.datum.R.S.Φ_b10 (𝒯 := N.datum.R.phases.fixed) N.length.1 le_rfl).trans
    (N.datum.R.S.cross_dual_eq N.datum.R.label)

/-- (B11) in the labels. -/
theorem seven_quantity : N.datum.R.Φ N.length.1 le_rfl (some .b11) =
    N.datum.framed.mixed 2 7 N.datum.framed.pairs :=
  (N.datum.R.S.Φ_b11 (𝒯 := N.datum.R.phases.fixed) N.length.1 le_rfl).trans
    (N.datum.R.S.framed_norms N.datum.R.label 2 7).2.1.symm

/-- (B12) in the labels. -/
theorem potential_quantity : N.datum.R.Φ N.length.1 le_rfl (some .b12) =
    N.datum.framed.mixed 2 7 (N.datum.framed.d N.potentials) :=
  (N.potential.Φ_b12 N.datum.R.phases.fixed N.length.1 le_rfl).trans
    (N.datum.R.S.framed_mixed N.datum.R.label (U := N.datum.R.S.grad N.B)
      (fun a _ hz => N.datum.R.S.framed_D N.datum.R.label (N.potential.smooth a.2)
        (fun _ _ => rfl) hz a.1.succ) 2 7).symm

end Record

/-- The enlarged constant of the atom data in the fixed connection corollary. -/
def PrefixChoices.fixedCost (Q : PrefixChoices p) (C_L Cz : ℝ) : ℝ :=
  Q.atomBound + 18*Q.waveBound*(Cz+1) + C_L + 5*Cz

theorem PrefixChoices.fixedCost_nonneg (Q : PrefixChoices p) {C_L Cz : ℝ} (hL : 0 ≤ C_L)
    (hz : 0 ≤ Cz) : 0 ≤ Q.fixedCost C_L Cz := by
  have h₁ := Q.one_le_atomBound
  have h₂ := Q.one_le_waveBound
  rw [fixedCost]
  positivity

theorem connectionConstant_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ connectionConstant K := by
  have h := ProductSlab.atomConstant_nonneg K
  rw [connectionConstant]
  positivity

namespace Prefix.Representation

variable {Q : PrefixChoices p} {M d ε K_R C_L Cz : ℝ} {N : Prefix.{u} Q M d ε}
    (R : N.Representation K_R C_L Cz)

/-- The paired births of the entry with the label a for the smooth array B. -/
theorem births (a : Fin 3 × Pair) : R.data.atoms.BirthRepresentation
    (ofFunction volume (openStrip 0 N.record.S) fun z =>
      ((arrayVector N.record.potentials z a : ℝ) : ℂ))
    (R.data.pairs N.record.datum.geometry.labelled.full
      (R.y a (zeroCap N.record.datum.geometry.labelled)) (R.g a)) := by
  have hc : ContinuousOn (fun z : Bel.ChartPoint => ((N.record.potentials a z : ℝ) : ℂ))
      (openStrip 0 N.record.S) :=
    (Complex.continuous_ofReal.comp_continuousOn (N.record.potential_labels a).continuousOn).mono
      openStrip_subset
  have he : ofFunction volume (openStrip 0 N.record.S)
      (fun z => ((N.record.potentials a z : ℝ) : ℂ)) =
        ofFunction volume (openStrip 0 N.record.S)
          (ProductSlab.lift (N.record.potentials a ∘ incl)) :=
    Wave.Normal.ofFunction_congr (fun z hz => (lift_incl (N.record.potentials a ∘ incl)
      (slabPoint N.record.datum.geometry (openStrip_subset hz))).symm)
        (hc.locallyIntegrableOn (openStrip 0 N.record.S).isOpen.measurableSet)
  exact he ▸ (R.wave a).paired.1

include R in
/-- The fixed connection part of step 2 of Lemma `st:fd180-2:uniform`. -/
theorem fixed_step {δ : ℝ} (H : SmallSizes δ M ε) (hδ : δ ≤ 1) (hL₁ : 1 ≤ C_L) (hz : 1 ≤ Cz)
    (hL : N.record.LeafBounds C_L) (h₂ : N.RemainderBounds Cz) :
    N.record.datum.R.Φ N.record.length.1 le_rfl (some .b9) +
      N.record.datum.R.Φ N.record.length.1 le_rfl (some .b10) ≤
        ENNReal.ofReal (connectionConstant (Q.fixedCost C_L Cz)*(M*ε)^2) ∧
    N.record.datum.R.Φ N.record.length.1 le_rfl (some .b11) +
      N.record.datum.R.Φ N.record.length.1 le_rfl (some .b12) ≤
        ENNReal.ofReal (connectionConstant (Q.fixedCost C_L Cz)*(M*ε)) := by
  let G := N.record.datum.geometry
  let P := R.chart.slab.product
  let B := arrayVector N.record.potentials
  have hW : 0 ≤ Q.waveBound := zero_le_one.trans Q.one_le_waveBound
  have hK : 0 ≤ Q.atomBound := zero_le_one.trans Q.one_le_atomBound
  have hL₀ : 0 ≤ C_L := zero_le_one.trans hL₁
  have hz₀ : 0 ≤ Cz := zero_le_one.trans hz
  have hm₀ : 0 < M*ε := N.record.q.m_pos
  have hm₁ : M*ε ≤ 1 := H.size.trans hδ
  have he : ε ≤ M*ε := le_mul_of_one_le_left H.pos.le H.one_le
  have hq : (M*ε)^2 ≤ M*ε := by
    rw [sq]
    exact mul_le_of_le_one_left hm₀.le hm₁
  have hw : 0 ≤ 18*Q.waveBound*(Cz+1) := by positivity
  set K := Q.fixedCost C_L Cz with hKd
  have hK₁ : Q.atomBound ≤ K := by rw [hKd,PrefixChoices.fixedCost]; linarith
  have hK₂ : 18*Q.waveBound*(Cz+1) ≤ K := by rw [hKd,PrefixChoices.fixedCost]; linarith
  have hK₃ : C_L + 5*Cz ≤ K := by rw [hKd,PrefixChoices.fixedCost]; linarith
  let D := R.data.atoms.enlarge hK₁
  have hA : D.A = G.labelled.entriesAt := R.entries
  have hU : ∀ a, ContDiffOn ℝ ∞ (N.record.potentials a) (slab N.record.S) :=
    N.record.potential_labels
  have hB : ContDiffOn ℝ ∞ B (slab N.record.S) := arrayVector_smooth hU
  have hAs : ContDiffOn ℝ ∞ G.labelled.entriesAt (slab N.record.S) := G.labelled.entriesAt_smooth
  have hc : ContDiffOn ℝ ∞ (P.curl B) (slab N.record.S) :=
    ProductSlab.FixedPhase.Product.curl_smooth hB
  have hB₀ : ∀ z ∈ slab N.record.S, ∀ a, B z a = N.record.potentials a z := fun _ _ _ => rfl
  have hA₀ : ∀ z ∈ slab N.record.S, ∀ a, G.labelled.entriesAt z a = G.pairs a z :=
    fun z hz a => entries_apply G hz a
  have hE₀ : ∀ z ∈ slab N.record.S, ∀ a, (G.labelled.entriesAt z - P.curl B z) a =
      N.record.remainder a z := fun z hz a =>
    congrArg₂ (· - ·) (entries_apply G hz a) (product_curl G R.chart hU hz a)
  have hEs : ContDiffOn ℝ ∞ (fun z => G.labelled.entriesAt z - P.curl B z) (slab N.record.S) :=
    hAs.sub hc
  have hh (a : Fin 3 × Pair) : D.BirthRepresentation (ofFunction volume (openStrip 0 N.record.S)
      fun z => ((B z a : ℝ) : ℂ)) (R.data.pairs G.labelled.full (R.y a (zeroCap G.labelled))
        (R.g a)) :=
    have h := R.births a
    ⟨h.measurable,h.finite,h.first,h.second⟩
  have budget : ∑ a, ∫ γ, D.budget (R.data.pairs G.labelled.full (R.y a (zeroCap G.labelled))
      (R.g a) γ) ∂ProductSlab.FixedPhase.birthMeasure N.record.S ≤ K*(M*ε) := by
    refine (Finset.sum_congr rfl fun a _ => ((R.wave a).paired.2.2.trans
      (R.radial_budget a).symm)).trans_le ((R.budget_sum hz₀).trans ?_)
    have h₁ : Cz*ε + M*(M*ε)^2 ≤ (Cz+1)*(M*ε) := by
      have := mul_le_mul_of_nonneg_left he hz₀
      linarith [H.quadratic]
    calc 18*Q.waveBound*(Cz*ε + M*(M*ε)^2) ≤ 18*Q.waveBound*((Cz+1)*(M*ε)) :=
          mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = 18*Q.waveBound*(Cz+1)*(M*ε) := by ring
      _ ≤ K*(M*ε) := mul_le_mul_of_nonneg_right hK₂ hm₀.le
  have linear : P.mixed ⊤ 6 D.A + P.mixed ⊤ 2 (P.grad D.A) + P.mixed ⊤ 6 (P.grad B) +
      P.mixed ⊤ 2 (P.grad₂ B) ≤ ENNReal.ofReal (K*(M*ε)) := by
    rw [hA,product_mixed G R.chart (fun z hz => value_len hA₀ hz),
      product_mixed G R.chart (fun z hz => grad_len G R.chart hA₀ hAs hz),
      product_mixed G R.chart (fun z hz => grad_len G R.chart hB₀ hB hz),
      product_mixed G R.chart (fun z hz => grad₂_len G R.chart hB₀ hB hz)]
    have l₁ : G.mixed ⊤ 6 G.pairs ≤ ENNReal.ofReal (C_L*(M*ε)) :=
      Optical.Lapse.Fields.mixed_top_of_leaf fun t ht => (hL.parts ht).1.2.2
    have l₂ : G.mixed ⊤ 2 (G.d G.pairs) ≤ ENNReal.ofReal (3*Cz*(M*ε)) :=
      Optical.Lapse.Fields.mixed_top_of_leaf fun t ht => h₂.connection_leaf ht hz₀ hm₁
    have l₃ : G.mixed ⊤ 6 (G.d N.record.potentials) ≤ ENNReal.ofReal (Cz*(M*ε)) :=
      Optical.Lapse.Fields.mixed_top_of_leaf fun t ht => (h₂.potential_leaf ht).1
    have l₄ : G.mixed ⊤ 2 (G.d (G.d N.record.potentials)) ≤ ENNReal.ofReal (Cz*(M*ε)) :=
      Optical.Lapse.Fields.mixed_top_of_leaf fun t ht => (h₂.potential_leaf ht).2.1
    refine (add_scaled (by positivity) hz₀ hm₀.le (add_scaled (by positivity) hz₀ hm₀.le
      (add_scaled hL₀ (by positivity) hm₀.le l₁ l₂) l₃) l₄).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) hK₃) hm₀.le
    ring
  have hz₁ : Cz ≤ K := le_trans (by linarith) hK₃
  have rest : P.mixed ⊤ 3 (P.grad fun z => D.A z - P.curl B z) ≤ ENNReal.ofReal (K*(M*ε)^2) := by
    rw [hA,product_mixed G R.chart (fun z hz => grad_len G R.chart hE₀ hEs hz)]
    refine (Optical.Lapse.Fields.mixed_top_of_leaf fun t ht => (h₂.error_leaf ht).2.2).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hz₁ (sq_nonneg _))
  have small : P.mixed 2 6 (fun z => D.A z - P.curl B z) +
      P.mixed 2 ⊤ (fun z => D.A z - P.curl B z) ≤ ENNReal.ofReal (K*(M*ε)) := by
    rw [hA,product_mixed G R.chart (fun z hz => value_len hE₀ hz),
      product_mixed G R.chart (fun z hz => value_len hE₀ hz)]
    obtain ⟨s₁,s₂⟩ := h₂.error_time hz₀
    refine (add_scaled hz₀ hz₀ (sq_nonneg _) s₁ s₂).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (le_trans (by linarith) hK₃) hq (sq_nonneg _)
      (hK.trans hK₁)
  obtain ⟨r₁,r₂⟩ := fixed_connection D hB hh hm₀ hm₁ budget linear rest small
  constructor
  · rw [N.record.null_quantity,N.record.cross_quantity]
    refine le_trans (le_of_eq (congrArg₂ (· + ·) ?_ ?_)) r₁
    · refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [hA]
      exact (product_dual G R.chart (fun a z hz => product_null G R.chart hz a) ht).symm
    · refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [hA]
      exact (product_dual G R.chart (fun a z hz => product_cross G R.chart hz a) ht).symm
  · rw [N.record.seven_quantity,N.record.potential_quantity]
    refine le_trans (le_of_eq (congrArg₂ (· + ·) ?_ ?_)) r₂
    · rw [hA]
      exact (product_mixed G R.chart (fun z hz => value_len hA₀ hz) 2 7).symm
    · exact (product_mixed G R.chart (fun z hz => grad_len G R.chart hB₀ hB hz) 2 7).symm

end Prefix.Representation

end Curvature.NormalRecord
