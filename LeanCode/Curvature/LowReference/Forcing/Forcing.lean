import Curvature.LowReference.Forcing.Source
import Curvature.LowReference.Prefix.Elliptic
import Curvature.LowReference.Prefix.Prefix

/-!
# Actual forcing in the graph source space

Lemma `st:fd180-2:forcing`. The elliptic lemma gives the potential datum at `(2,L)` and the forcing
datum at `(2,2L)` with parameters that depend on the low choices only. The low potential theorem
gives a continuous path of `□U` in the energy space, so `□U` is an element of the source space, and
the bootstrap bound of the source quantity gives its norm. If the five quadratic quantities are at
most `b ≥ m²`, the massless forcing theorem at the constant `max(1,C_pot)` bounds every entry, and
the sum over the eighteen independent entries bounds the source quantity.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.NormalRecord

open Initial.Annulus (Parameters)
open Optical.Lapse
open Optical.NormalizedPhase.Interval
open ProductSlab (HomForcing)
open Strategy (Pair)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

namespace Record

variable {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

/-- The norm `‖F‖_𝔉` of the source space on the product of the record. -/
abbrev sourceSize (F : HomForcing 0 N.S) : ℝ≥0∞ :=
  N.datum.geometry.labelled.homNorm N.datum.geometry.labelled.full F

/-- The first conclusion of `st:fd180-2:forcing` for the entry `U = (B_l)_{αβ}`. The element `F` of
the source space `𝔉` is `□U`, with the slices in their `L⁶(dx)` realization. -/
structure ForcingEntry (l : Fin 3) (α β : Fin 4) (F : HomForcing 0 N.S) : Prop where
  /-- `F(t) = □U(t)` in `L⁶(dx)` for almost every time -/
  realizes : Realizes F (N.waveEntry l α β)
  /-- the slices `□U(t)` form a continuous path in the energy space, up to both caps -/
  path : EnergyCurve N.S (N.waveEntry l α β)
  /-- `□U` is the trace of the covariant Hessian on the slab -/
  wave : ∀ z ∈ slab N.S,
    N.waveEntry l α β z = N.datum.R.S.setting.box (N.potentialEntry l α β) (N.product z)
  /-- `‖F‖_𝔉 ≤ M m²` -/
  size : N.sourceSize F ≤ ENNReal.ofReal (μ.M * N.q.m ^ 2)
  /-- `T²U = ΔU + ∑ a_i e_i U - F` -/
  splitting : ∀ z ∈ slab N.S, let U : Bel.ChartPoint → ℝ := fun z => N.potentialMatrix l z α β
    N.datum.framed.dT (N.datum.framed.dT U) z = N.datum.framed.lap U z +
      ∑ i, N.datum.framed.a i z * N.datum.framed.ds U i z - N.waveEntry l α β z

/-- The conclusions of `st:fd180-2:forcing` with the constant `C` for all scalar entries of the
potential. The element `F` is determined by `□U`. -/
structure ForcingBounds (C : ℝ) : Prop where
  source : ∀ (l : Fin 3) (α β : Fin 4), ∃ F : HomForcing 0 N.S, N.ForcingEntry l α β F
  /-- `‖F‖_𝔉 + ‖F‖_{L²_tL⁶} ≤ C b` if the five quadratic quantities are at most `b ≥ m²` -/
  entry : ∀ b : ℝ, N.q.m ^ 2 ≤ b → N.QuadraticBounds b → ∀ (l : Fin 3) (α β : Fin 4)
    (F : HomForcing 0 N.S), Realizes F (N.waveEntry l α β) →
      N.sourceSize F + N.datum.framed.mixed 2 6 (fun _ : Unit => N.waveEntry l α β) ≤
        ENNReal.ofReal (C * b)
  /-- `Φ_F(S) ≤ 18 C b` -/
  total : ∀ b : ℝ, N.q.m ^ 2 ≤ b → N.QuadraticBounds b →
    N.datum.R.Φ N.length.1 le_rfl none ≤ ENNReal.ofReal (18 * C * b)

variable {N}

/-- The intrinsic norm of the element of the source space is the norm of the frame gradient. -/
theorem sourceSize_eq {l : Fin 3} {α β : Fin 4} (hP : EnergyCurve N.S (N.waveEntry l α β))
    {F : HomForcing 0 N.S} (h : Realizes F (N.waveEntry l α β)) :
    N.sourceSize F = N.datum.framed.bulk (N.datum.framed.ds (N.waveEntry l α β)) := by
  obtain ⟨F',h',he⟩ := N.exists_forcing (N.waveEntry_smooth l α β) hP
  rw [h.unique h']
  exact he

end Record

private theorem sum_eighteen {f : Fin 3 × Pair → ℝ≥0∞} {c : ℝ} (h : ∀ a, f a ≤ ENNReal.ofReal c) :
    ∑ a, f a ≤ ENNReal.ofReal (18 * c) := by
  refine (Finset.sum_le_sum fun a _ => h a).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Strategy.Slab.card_potential,nsmul_eq_mul,
    ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  rfl

/-- **Lemma** `st:fd180-2:forcing` for every normal record. The thresholds and the constant depend
on the low choices only. They are chosen before the multipliers `C₀, M, d_*`, the size and the
record. -/
theorem forcing_record (L : Low p) : ∃ d₃ δ₃ C : ℝ, 0 < d₃ ∧ 0 < δ₃ ∧ 1 ≤ C ∧
    ∀ {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε), μ.d ≤ d₃ → N.q.m ≤ δ₃ →
      N.ForcingBounds C := by
  obtain ⟨d₁,δ₁,P,hd,hδ,-,-,-,-,-,hE⟩ := elliptic.{u} L
  obtain ⟨m₀,Cp,hm,-,-,hP⟩ := low_potential P
  obtain ⟨_,Cf,-,hC,hF⟩ := massless_forcing one_le_two
    (show (1:ℝ) ≤ 2 * P.L by linarith [P.one_le_L]) (le_max_left 1 Cp)
  refine ⟨d₁,min 1 (min δ₁ m₀),Cf,hd,lt_min one_pos (lt_min hδ hm),hC,fun {μ ε} N h₁ h₂ => ?_⟩
  have h₃ := h₂.trans (min_le_right _ _)
  have H := hE N h₁ (h₃.trans (min_le_left _ _))
  have K := hP H.potentialData (h₃.trans (min_le_right _ _))
  have hw (l : Fin 3) (α β : Fin 4) : EnergyCurve N.S (N.waveEntry l α β) := K.wave l α β
  have hb (b : ℝ) (h₀ : N.q.m ^ 2 ≤ b) (hΦ : N.QuadraticBounds b) (l : Fin 3) (α β : Fin 4) :
      N.datum.framed.bulk (N.datum.framed.ds (N.waveEntry l α β)) +
        N.datum.framed.mixed 2 6 (fun _ : Unit => N.waveEntry l α β) ≤ ENNReal.ofReal (Cf * b) :=
    (hF H.forcingData (H.triple K h₀ hΦ) l α β).2.1
  refine ⟨fun l α β => ?_,fun b h₀ hΦ l α β F h => ?_,fun b h₀ hΦ => ?_⟩
  · obtain ⟨F,h,he⟩ := N.exists_forcing (N.waveEntry_smooth l α β) (hw l α β)
    exact ⟨F,h,hw l α β,fun z hz => N.waveEntry_box l α β hz,
      he.trans_le ((N.wave_bulk_le l α β).trans N.source_size),
      fun z _ => N.waveEntry_splitting l α β z⟩
  · rw [Record.sourceSize_eq (hw l α β) h]
    exact hb b h₀ hΦ l α β
  · rw [mul_assoc]
    exact N.source_le_sum.trans (sum_eighteen fun a =>
      le_self_add.trans (hb b h₀ hΦ a.1 a.2.val.1 a.2.val.2))

/-- **Lemma** `st:fd180-2:forcing`. The thresholds and the constant depend on the low choices of
the prefix only. They are chosen before `M`, `d_*`, the size ε and the prefix. -/
theorem forcing (Q : PrefixChoices p) : ∃ d₃ δ₃ C : ℝ, 0 < d₃ ∧ 0 < δ₃ ∧ 1 ≤ C ∧
    ∀ {M d ε : ℝ} (X : Prefix.{u} Q M d ε), d ≤ d₃ → M * ε ≤ δ₃ →
      X.record.ForcingBounds C := by
  obtain ⟨d₃,δ₃,C,h₁,h₂,h₃,h⟩ := forcing_record.{u} Q.low
  exact ⟨d₃,δ₃,C,h₁,h₂,h₃,fun X hd hm => h X.record hd hm⟩

end Curvature.NormalRecord
