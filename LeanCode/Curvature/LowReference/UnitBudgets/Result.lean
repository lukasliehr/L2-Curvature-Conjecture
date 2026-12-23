import Curvature.LowReference.UnitBudgets.Datum
import Curvature.LowReference.UnitBudgets.SecondForm
import Curvature.Recovery.Budgets.ReferenceBudgets

/-!
# Improvement and intrinsic budgets on one prefix

Lemma `st:fd180-6:budgets`. A numerical record determines `0 < ρ ≤ 1` and constants `U_j ≥ 1`,
which precede the size, the datum, its sign and the product. For every signed datum at the numbers
of the record with `η ≤ C₀ρ` every provisional product is a datum of `st:fd179-1:prefix` of the size
`m = Mε` with one short datum on `[0,S]`. It has all conclusions of
`st:a20-reference-budgets:main` with the constants `U_j`, its comparison quantities are the finite
numbers `m + P_j(Σ_r)`, and at S one has `Φ_j(S) ≤ b_j/2` on `J_ref` and `D(S) ≤ d_*/2`.

Here `U₀ = C`, `U₁ = max(C₁,C)` and `U_j = C_j` for `j > 1`, where `C`, `C_j` are the constants of
the intrinsic theorem at the parameters `M`, `K_ℓ`, `R_* = R_b`, the Hessian family, `C_g` and
`C_wave` of the record.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

/-! ### Larger constants in the intrinsic budgets -/

namespace Curvature.Recovery.Budgets

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

variable {κ : PrefixConstants} {S : ℝ} {D : PrefixDatum.{u} κ S}

/-- The intrinsic budgets hold with all larger constants. -/
theorem IntrinsicBudgets.mono {R : EntryFamilies D} {C C' : ℝ} {Cm Cm' : ℕ → ℝ}
    (h : IntrinsicBudgets R C Cm) (hC : C ≤ C') (hm : ∀ m, 1 ≤ m → Cm m ≤ Cm' m) :
    IntrinsicBudgets R C' Cm' := by
  have hη : 0 ≤ κ.M * D.ε := mul_nonneg (zero_le_one.trans κ.one_le_M) D.pos.le
  exact {
    waves := h.waves
    families := h.families
    budgets := h.budgets
    zero_fields := fun K hK => (h.zero_fields K hK).trans (by gcongr)
    zero_sources := fun K => (h.zero_sources K).trans (by gcongr)
    second_rate := h.second_rate
    scalar := fun K => (h.scalar K).trans (by gcongr)
    gradient := fun K => (h.gradient K).trans (by gcongr)
    orders := fun m h₁ K hK => (h.orders m h₁ K hK).mono (hm m h₁) hη
    mixed := fun m h₁ K hK => (h.mixed m h₁ K hK).trans (by gcongr; exact hm m h₁)
    leaves := fun m h₁ => (h.leaves m h₁).trans (by gcongr; exact hm m h₁)
    curvature := h.curvature.trans (by gcongr; exact hm 1 le_rfl)
    first := h.first.trans (by gcongr) }

end Curvature.Recovery.Budgets

namespace Curvature.NormalRecord

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold
attribute [local instance] Time.Domain.charts Time.Domain.manifold

open Initial.Annulus (Parameters)
open LowReference (LowEstimates whole)
open LowReference.Selected (SignedDatum referenceValue)
open ProductSlab (cauchyConstant)
open Recovery (ClosedCut)
open Recovery.Budgets
open Restart.GraphSlab (interval)
open Strategy (ReferenceLabel)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The condition `η ≤ C₀ρ` has the same effect as a smaller E in the local size test:
`min(η_loc(E),C₀ρ) = η_loc(min(E,ρ/M))`. -/
theorem UnitScale.ηloc_min (U : UnitScale p) (hM : 0 < U.base.M) (E ρ : ℝ) :
    min (U.ηloc E) (U.base.choices.C₀ * ρ) = U.ηloc (min E (ρ / U.base.M)) := by
  have h : U.base.choices.C₀ * U.base.M * min E (ρ / U.base.M) =
      min (U.base.choices.C₀ * U.base.M * E) (U.base.choices.C₀ * ρ) := by
    rw [mul_min_of_nonneg _ _ (mul_pos U.base.C₀_pos hM).le]
    congr 1
    field_simp
  rw [UnitScale.ηloc,UnitScale.ηloc,h]
  simp only [min_assoc,min_comm,min_left_comm]

namespace NumericalRecord

variable {P : UnitPreparation.{u} p} (R : NumericalRecord P)

section Conclusions

variable {Y : SignedDatum A R.signedNumbers} {hY : Y.Prepared P.common.cap.input} {S : ℝ}

/-- The conclusions of `st:fd180-6:budgets` with the constants `U_j` on a provisional product V of
the signed datum Y, for one datum D of `st:fd179-1:prefix` at the parameters of the record. -/
structure UnitBudgets (U : ℕ → ℝ) (V : Y.ProvisionalProduct.{u} hY S)
    (D : PrefixDatum.{0} R.prefixConstants S) : Prop where
  /-- The collar data, the signed phases and the normalized potential of D are those of the normal
  record of V in the original labels. -/
  reference : D.toReferenceProduct = (R.normal V).reference
  /-- The intrinsic size of D is `m = Mε`. -/
  size : D.ε = Y.ε ∧ R.prefixConstants.M * D.ε = Y.m
  /-- (a), (b), (c) of `st:fd179-1:low` at the size m with the constant `U₀`. -/
  low : LowEstimates D.framed D.entries D.faces (U 0) Y.m
  /-- There are paths, sources and versions of the corrected sources for all entries of `d^jB`. -/
  entries : Nonempty (EntryFamilies D)
  /-- For every choice of them all conclusions of `st:a20-reference-budgets:main` hold with `U₀` and
  `U_j`, for the entries with the first index raised and for the lowered ones. -/
  budgets : ∀ E : EntryFamilies D, IntrinsicBudgets E (U 0) U ∧ LoweredFamilies E
  /-- The one short datum on `[0,S]` has `Λ = 2`, `K = C_S = K_W`, the prepared weight `θ = η_*` and
  the leaf constant `C_Lm`, with `C_U = 3·10⁶K_W²` and `C_I' ≤ C̄_I`. -/
  short : D.short.Λ = 2 ∧ D.short.K = P.choices.wave.K ∧ D.short.ε = Y.ε ∧ D.short.M = R.M ∧
    D.short.θ = P.choices.wave.η ∧ D.short.N = R.endpoint.CL * Y.m ∧
    D.short.C_S = P.choices.wave.K ∧
    D.short.data.impulse.C_U = cauchyConstant P.choices.wave.K ∧
    D.short.data.impulse.C_I ≤ P.choices.capBound
  /-- `α = C_Rm` with `C_R = C₀√2K_R`. The coefficient of the impulse data is `α/θ`. -/
  residual : D.short.data.alpha = P.C₀ * √2 * P.errors.K * Y.m ∧
    D.short.data.impulse.C_R = D.short.data.alpha / D.short.θ
  /-- `D_j(r) = m + P_j(Σ_r)` with the geometric size of the full leaf, for every `0 ≤ r ≤ S`. -/
  comparison : ∀ (j : ℕ) (s : D.framed.J), D.framed.slab.geometricSize Y.m j s =
    ENNReal.ofReal Y.m + V.product.development.leafSize ⟨s.val,s.property⟩ j
  /-- The comparison quantity of the intrinsic budgets on a cut `[r,b]` is `m + P_j(Σ_r)`. -/
  cuts : ∀ (K : ClosedCut D.framed.J) (j : ℕ), D.framed.slab.sizeD K Y.m j =
    ENNReal.ofReal Y.m + V.product.development.leafSize ⟨K.left,K.start.property⟩ j
  /-- `m + P_j(Σ_r) < ∞` for `0 ≤ r ≤ S`, the last time included. -/
  finite : ∀ (j : ℕ) (s : interval V.product.positive),
    ENNReal.ofReal Y.m + V.product.development.leafSize s j < ⊤
  /-- `P_0(Σ_r) ≤ D_0(r) ≤ U₀m`. -/
  zero : ∀ s : interval V.product.positive,
    ENNReal.ofReal Y.m + V.product.development.leafSize s 0 ≤ ENNReal.ofReal (U 0 * Y.m)
  /-- `P_j(Σ_r) ≤ U_j(m + P_j(Σ_0))` for `j ≥ 0` and `0 ≤ r ≤ S`. -/
  leaves : ∀ (j : ℕ) (s : interval V.product.positive),
    V.product.development.leafSize s j ≤ ENNReal.ofReal (U j) *
      (ENNReal.ofReal Y.m +
        V.product.development.leafSize ⟨0,(interval V.product.positive).zero⟩ j)
  /-- `‖k(r)‖_{L^∞(Σ_r)} ≤ U₁(m + P_1(Σ_0))` for `0 ≤ r ≤ S`. -/
  second :
    letI : MeasurableSpace V.product.M := borel V.product.M
    haveI : BorelSpace V.product.M := ⟨rfl⟩
    ∀ s : interval V.product.positive,
      eLpNorm (V.product.development.secondLength s) ⊤ (V.product.development.volume s) ≤
        ENNReal.ofReal (U 1) * (ENNReal.ofReal Y.m +
          V.product.development.leafSize ⟨0,(interval V.product.positive).zero⟩ 1)
  /-- `Φ_j(S) ≤ b_j/2` for `j ∈ J_ref`. -/
  values : ∀ j ∈ ReferenceLabel.all,
    referenceValue V.product.spacePhases V.product.positive le_rfl j ≤
      ENNReal.ofReal (ReferenceLabel.bound R.M Y.ε j / 2)
  /-- `D(S) ≤ d_*/2`. -/
  distortion : V.product.distortion S ≤ ENNReal.ofReal (R.d / 2)

end Conclusions

/-- **Lemma** `st:fd180-6:budgets`. The numbers ρ and `U_j` depend only on the numerical record.
For every signed datum at the numbers of the record with `η ≤ C₀ρ` and every provisional product of
it the conclusions of `UnitBudgets` hold for one datum of `st:fd179-1:prefix` at the size
`m = Mε`. -/
theorem intrinsic_budgets : ∃ ρ ∈ Ioc (0:ℝ) 1, ∃ U : ℕ → ℝ, (∀ j, 1 ≤ U j) ∧ U 0 ≤ U 1 ∧
    ∀ Y : SignedDatum A R.signedNumbers, Y.η ≤ P.C₀ * ρ →
      ∀ (hY : Y.Prepared P.common.cap.input) {S : ℝ} (V : Y.ProvisionalProduct.{u} hY S),
        ∃ D : PrefixDatum.{0} R.prefixConstants S, R.UnitBudgets U V D := by
  obtain ⟨ρ,hρ,C,hC,Cm,hCm,H⟩ := reference_budgets.{0} R.prefixConstants
  let U : ℕ → ℝ := fun j => match j with
    | 0 => C
    | 1 => max (Cm 1) C
    | j + 2 => Cm (j + 2)
  have hU (j : ℕ) (hj : 1 ≤ j) : Cm j ≤ U j := by
    match j, hj with
    | 1, _ => exact le_max_left _ _
    | j + 2, _ => exact le_rfl
  have h₀₁ : U 0 ≤ U 1 := le_max_right _ _
  have h₁ (j : ℕ) : 1 ≤ U j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact hC
    · exact (hCm j hj).trans (hU j hj)
  refine ⟨ρ,hρ,U,h₁,h₀₁,fun Y hη hY S V => ?_⟩
  -- the size test is `m ≤ ρ`
  have hC₀ : 0 < P.C₀ := (by norm_num : (0:ℝ) < 16).trans_le (le_max_left _ _)
  have hηm : Y.η = P.C₀ * Y.m := Y.scales.2.2.2.2.2.2.2
  have hm : Y.m ≤ ρ := le_of_mul_le_mul_left (hηm.symm.trans_le hη) hC₀
  have hm₀ : 0 < Y.m := (R.datum_tests Y).2.1.1
  obtain ⟨E,hE⟩ := (R.improved_bounds V).short
  obtain ⟨hlow,hfin,⟨F⟩,hb⟩ := H (R.prefixDatum V E) hm
  have hB (F : EntryFamilies (R.prefixDatum V E)) : IntrinsicBudgets F (U 0) U :=
    (hb F).1.mono le_rfl hU
  have hs (j : ℕ) (s : interval V.product.positive) := R.admissible.normal_size
    (R.datum_tests Y).2.2.1 V Y.m j ⟨s.val,s.property⟩
  have hz (s : interval V.product.positive) :
      ENNReal.ofReal Y.m + V.product.development.leafSize s 0 ≤ ENNReal.ofReal (U 0 * Y.m) :=
    (hs 0 s).symm.trans_le (low_geometric hlow ⟨s.val,s.property⟩)
  obtain ⟨hv,hd⟩ := R.half_bounds V
  refine ⟨R.prefixDatum V E,{
    reference := rfl
    size := ⟨rfl,rfl⟩
    low := hlow
    entries := ⟨F⟩
    budgets := fun F => ⟨hB F,(hb F).2⟩
    short := ⟨hE.1,hE.2.1,hE.2.2.1,hE.2.2.2.1,hE.2.2.2.2.1,hE.2.2.2.2.2.1,hE.2.2.2.2.2.2.1,
      hE.2.2.2.2.2.2.2.1,hE.2.2.2.2.2.2.2.2.1⟩
    residual := ⟨hE.2.2.2.2.2.2.2.2.2,(mul_div_cancel_right₀ _ E.chart.pos.ne').symm⟩
    comparison := fun j s => hs j ⟨s.val,s.property⟩
    cuts := fun K j => hs j ⟨K.left,K.start.property⟩
    finite := fun j s => (hs j s).symm.trans_lt (hfin j ⟨s.val,s.property⟩)
    zero := hz
    leaves := fun j s => ?_
    second := ?_
    values := hv
    distortion := hd }⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine (le_add_self.trans (hz s)).trans ?_
      rw [ENNReal.ofReal_mul (zero_le_one.trans (h₁ 0))]
      gcongr
      exact le_self_add
    · have h := iSup_le_iff.mp ((hB F).leaves j hj) ⟨s.val,s.property⟩
      have h₂ := (R.admissible.normal_leaf (R.datum_tests Y).2.2.1 V j
        ⟨s.val,s.property⟩).symm.trans_le h
      exact h₂.trans_eq (congrArg (ENNReal.ofReal (U j) * ·)
        (hs j ⟨0,(interval V.product.positive).zero⟩))
  · intro s
    have h := iSup_le_iff.mp (hB F).curvature ⟨s.val,s.property⟩
    have h₂ := (R.admissible.normal_second (R.datum_tests Y).2.2.1 V
      ⟨s.val,s.property⟩).trans_le (le_add_self.trans h)
    exact h₂.trans_eq (congrArg (ENNReal.ofReal (U 1) * ·)
      (hs 1 ⟨0,(interval V.product.positive).zero⟩))

end NumericalRecord
end Curvature.NormalRecord
