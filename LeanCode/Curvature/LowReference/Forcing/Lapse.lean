import Curvature.LowReference.Forcing.LapseWave

/-!
# The low intrinsic fields of the prepared product

Lemma `st:fd179-1:lapse`. The low choices `Q` of the prefix and `C_A ≥ 1` are fixed first. The
constant `C_g` is chosen after `M` and before the threshold `d`, the size `ε` and the prefix. The
product, the frame and the potential of the prefix are those of `Record.reference`. By
`FramedProduct.reference` and `FramedProduct.lapse_range` the product is a reference slab with
`1/2 ≤ n ≤ 1`, and the pointwise identity `T²B = H_sc - G` is `LowReference.time_time`.
-/

open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.NormalRecord

open Initial.Annulus (Parameters)
open LowReference (ProductEstimates WaveEstimates)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The intrinsic size `m = Mε` of a prefix lies in `(0,1]`. -/
theorem Prefix.size {Q : PrefixChoices p} {M d ε : ℝ} (X : Prefix.{u} Q M d ε) :
    0 < M * ε ∧ M * ε ≤ 1 :=
  ⟨X.record.q.m_pos,X.record.sizes.2.2.2.2.1.trans X.record.unit⟩

/-- The source hypothesis of `LapseInput` from the conclusions of the forcing lemma
`st:fd180-2:forcing` when the five quadratic quantities are at most `b`. -/
theorem Record.ForcingBounds.source_input {L : Low p} {μ : Multipliers L} {ε : ℝ}
    {N : Record.{u} μ ε} {C b CA : ℝ} (h : N.ForcingBounds C) (h₀ : N.q.m ^ 2 ≤ b)
    (hΦ : N.QuadraticBounds b) (hb : C * b ≤ CA * N.q.m ^ 2) (l : Fin 3) (q : Strategy.Pair) :
    ∃ F, N.ForcingEntry l q.val.1 q.val.2 F ∧ N.sourceSize F +
      N.datum.framed.mixed 2 6 (fun _ : Unit => N.waveEntry l q.val.1 q.val.2) ≤
        ENNReal.ofReal (CA * N.q.m ^ 2) := by
  obtain ⟨F,hF⟩ := h.source l q.val.1 q.val.2
  exact ⟨F,hF,(h.entry b h₀ hΦ l _ _ F hF.realizes).trans (ENNReal.ofReal_le_ofReal hb)⟩

/-- **Lemma** `st:fd179-1:lapse` for every constant `C₂ ≥ 1` in the conclusions of the remainder
lemma `st:fd180-2:remainder`. The number `C_g` depends only on the low choices, `C₂`, `C_A` and `M`.
The fields (a) and (b) of `st:fd179-1:low` hold at the intrinsic size `m = Mε`. -/
theorem intrinsic_fields (Q : PrefixChoices p) {C₂ CA : ℝ} (h₂ : 1 ≤ C₂) (hA : 1 ≤ CA) {M : ℝ}
    (hM : 1 ≤ M) : ∃ Cg : ℝ, 1 ≤ Cg ∧ ∀ {d ε : ℝ} (X : Prefix.{u} Q M d ε),
      X.RemainderBounds C₂ → X.record.LapseInput CA →
        ProductEstimates X.record.reference.framed Cg (M * ε) ∧
          WaveEstimates X.record.reference.framed X.record.reference.entries Cg (M * ε) := by
  obtain ⟨h,hh,hL⟩ := Record.product_estimates.{u} Q.low
  have hAM : 1 ≤ CA * M := one_le_mul_of_one_le_of_one_le hA hM
  refine ⟨38 * (h + CA * M) + 36 * (C₂ + CA),by linarith,fun X R H => ⟨?_,?_⟩⟩
  · exact hL X.record hA H (show 38 * (h + CA * M) ≤ _ by linarith)
  · exact wave_estimates h₂ hA R H (by linarith)

/-- **Lemma** `st:fd179-1:lapse` at the uniform constant `C₂` of the remainder lemma. The numbers
`d₂, δ₂, C₂` depend only on the low choices. For each `C_A ≥ 1` and `M ≥ 1` there is `C_g ≥ 1` such
that every prepared prefix with `d ≤ d₂` and `Mε ≤ δ₂` has the estimates and the paths of the
remainder lemma, and the bounds `LapseInput` give the fields (a) and (b) of `st:fd179-1:low` at the
intrinsic size `m = Mε`. -/
theorem prepared_fields (Q : PrefixChoices p) : ∃ d₂ δ₂ C₂ : ℝ, 0 < d₂ ∧ 0 < δ₂ ∧ δ₂ ≤ 1 ∧ 1 ≤ C₂ ∧
    (∀ {M d ε : ℝ} (X : Prefix.{u} Q M d ε), d ≤ d₂ → M * ε ≤ δ₂ → X.RemainderBounds C₂) ∧
    ∀ {CA : ℝ}, 1 ≤ CA → ∀ {M : ℝ}, 1 ≤ M → ∃ Cg : ℝ, 1 ≤ Cg ∧
      ∀ {d ε : ℝ} (X : Prefix.{u} Q M d ε), d ≤ d₂ → M * ε ≤ δ₂ → X.record.LapseInput CA →
        ProductEstimates X.record.reference.framed Cg (M * ε) ∧
          WaveEstimates X.record.reference.framed X.record.reference.entries Cg (M * ε) := by
  obtain ⟨d₂,δ₂,C₂,hd,hδ,hδ₁,h₂,hR⟩ := remainder_bounds.{u} Q
  refine ⟨d₂,δ₂,C₂,hd,hδ,hδ₁,h₂,hR,fun {CA} hA {M} hM => ?_⟩
  obtain ⟨Cg,hC,h⟩ := intrinsic_fields.{u} Q h₂ hA hM
  exact ⟨Cg,hC,fun X hXd hXm H => h X (hR X hXd hXm) H⟩

end Curvature.NormalRecord
