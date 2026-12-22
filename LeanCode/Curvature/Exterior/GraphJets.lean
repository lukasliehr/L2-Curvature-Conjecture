import Curvature.Exterior.GraphJets.Step
import Curvature.Exterior.GraphJets.Source

/-!
# Higher estimates for the maximal graph

Lemma 70.11 (`st:fd094-1:graph-jets`). The order-two estimate starts
with the undifferentiated equation at exponent twelve. The first
differentiated equation uses that bound twice. Later right sides
need only one top-order L⁶ derivative. The cap on the metric constants
is required through order d at the dth step, uniformly in the chart.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GraphJets

open Interior (Space O)
open Extension.Classical (holderNorm)
open Optical.JetProducts (jet)

variable {H τ L : ℝ} {n : ℕ}

def Uniform (n : ℕ) (τ H L K : ℝ) : Prop :=
  ∀ {p : Parameters} {η M t : ℝ} {f : Fields} {j : ℕ} {c : Space} {C : ℕ → ℝ}
    {Y : ℝ × Space → Space} (d : Comparison p η f j c τ M C),
    Buffered d H Y → t ∈ Icc 0 (width f j) → (∀ i ≤ n, C i ≤ L) →
    Regularity n (u d Y t) (f.enlarged η j) K

theorem second (hτ : 0 < τ) (H : ℝ) (hL : 1 ≤ L) :
    ∃ K : ℝ, 1 ≤ K ∧ Uniform 2 τ H L K := by
  obtain ⟨D,hD,hd⟩ := forcing_value hL hτ
  obtain ⟨B,hB,hb⟩ := start H D
  obtain ⟨F,_,hf⟩ := source_base hL hB hτ
  obtain ⟨K,hK,hk⟩ := advance 1 B F
  refine ⟨K,hK,?_⟩
  intro p η M t f j c C Y d h ht hc
  have ha := (sizes h).2.1
  have hs := hb h ht le_rfl (fun z hz =>
    (hd h ht hz (fun i hi => hc i (by omega))).trans (mul_le_mul_of_nonneg_left ha hD.le))
  exact hk h ht hs.jet_le (hf d h ht hc hs)

theorem higher (hτ : 0 < τ) (H : ℝ) (hL : 1 ≤ L) (hn : 2 ≤ n) :
    ∃ K : ℝ, 1 ≤ K ∧ Uniform n τ H L K := by
  induction n, hn using Nat.le_induction with
  | base => exact second hτ H hL
  | succ q hq ih =>
    obtain ⟨B,hB,hb⟩ := ih
    obtain ⟨F,_,hf⟩ := source_level hq hL hB hτ
    obtain ⟨K,hK,hk⟩ := advance q B F
    refine ⟨K,hK,?_⟩
    intro p η M t f j c C Y d h ht hc
    have hu := hb d h ht (fun i hi => hc i (Nat.le_succ_of_le hi))
    exact hk h ht hu.jet_le (hf d h ht hc hu.toLevel)

/-- A single order cap may be taken to be the maximum of one and
the first n+1 specified metric constants. The conclusion also records
the corresponding operator jets on the full quarter ball. -/
theorem estimate (hτ : 0 < τ) (H : ℝ) (hL : 1 ≤ L) (hn : 2 ≤ n) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {p : Parameters} {η M t : ℝ} {f : Fields} {j : ℕ} {c : Space}
      {C : ℕ → ℝ} {Y : ℝ × Space → Space} (d : Comparison p η f j c τ M C),
      Buffered d H Y → t ∈ Icc 0 (width f j) → (∀ i ≤ n, C i ≤ L) →
      holderNorm (O (1/4)) n (1/2) (u d Y t) ≤ ENNReal.ofReal (K * f.enlarged η j) ∧
        ∀ z ∈ O (1/4), jet n (u d Y t) z ≤ K * f.enlarged η j := by
  obtain ⟨K,hK,hk⟩ := higher hτ H hL hn
  refine ⟨K,hK,?_⟩
  intro p η M t f j c C Y d h ht hc
  have hu := hk d h ht hc
  exact ⟨(holder_restrict (quarter_lt_radius n).le _ n).trans hu.holder,
    fun _ hz => hu.jet_le _ (quarter_subset n hz)⟩

end Curvature.Exterior.GraphJets
