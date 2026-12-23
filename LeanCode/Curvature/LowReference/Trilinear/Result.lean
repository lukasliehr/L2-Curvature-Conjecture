import Curvature.LowReference.Bilinear.Result
import Curvature.LowReference.Forcing.Quantities
import Curvature.LowReference.Prefix.Screens
import Curvature.LowReference.Trilinear.Arrays
import Curvature.LowReference.Trilinear.Tests

/-!
# Scalar and curvature bilinear improvements

Lemma `st:fd180-2:bilinear`. On a prefix let all entries of the potential B have radial data on
`[0,S]` in the sense of Definition `st:fm178-1:signed-data`, with the sum `P_B` of their budgets,
and let `e_rem` be the norm of the remainder `A - curl B` in `L²_t L^∞`. With one fixed number C
the scalar constant satisfies `Φ₈^ref(S) ≤ C(P_B + e_rem)`. If J bounds the norms of the section
gradients of `A`, `dB`, `TB` on all full faces and E the norms of their spatial derivatives on all
slices, then `Φ₅(S) + Φ₆(S) ≤ C(P_B J + e_rem E)`. The electric product satisfies
`Φ₇(S) ≤ C P_B m` with `m = Mε`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal NNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.NormalRecord

open Angular (Space Sphere)
open Bel (ChartPoint)
open Initial.Annulus (Parameters)
open LowReference.Trilinear
open Optical.Lapse (curlArray slab)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase.Interval
open Strategy (Pair)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The fixed constant of the lemma. -/
def bilinearConstant : ℝ := 360 * Real.pi

theorem one_le_bilinearConstant : 1 ≤ bilinearConstant := by
  have := Real.pi_gt_three
  rw [bilinearConstant]
  linarith

section Hypotheses

variable {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε) {ι : Type*} [Fintype ι]
    (F : ι → ChartPoint → ℝ)

/-- The hypotheses on one array F: J bounds the norms of its section gradient on all full faces and
E the norms of its spatial derivatives on all slices, both caps included. -/
structure Record.ArrayBounds (J E : ℝ≥0∞) : Prop where
  screen : ∀ (σ : Sign) (θ : Sphere) (v : ℝ),
    eLpNorm (N.phases.screen σ θ F) 2 (N.phases.face σ θ v) ≤ J
  leaf : ∀ t ∈ Icc 0 N.S, N.datum.framed.leafSize t 2 (N.datum.framed.d F) ≤ E

/-- A full face is the cut with `r = 0` and `s = S`, so its norm is at most the supremum over the
cuts. -/
theorem Record.full_le_screenNorm (σ : Sign) (θ : Sphere) (v : ℝ) :
    eLpNorm (N.phases.screen σ θ F) 2 (N.phases.face σ θ v) ≤ N.screenNorm F := by
  have h : N.cutMeasure 0 N.S σ θ v = N.phases.face σ θ v := by
    have hu : {q : N.datum.framed.times × Space | q.1.val ∈ Icc 0 N.S} = univ :=
      eq_univ_of_forall fun q => q.1.property
    rw [Record.cutMeasure,hu,Measure.restrict_univ]
  rw [← h]
  exact le_iSup_of_le σ (le_iSup_of_le θ (le_iSup_of_le v (le_iSup_of_le 0
    (le_iSup_of_le N.S le_rfl))))

end Hypotheses

private theorem first_sum {C₀ C L P e E : ℝ≥0∞} (h₀ : C₀ ≤ C) (h₁ : 1 ≤ C) :
    C₀ * L * P + e * E ≤ C * (P * L + e * E) := by
  rw [mul_add,mul_assoc,mul_comm L]
  exact add_le_add (mul_le_mul_left h₀ _) (le_mul_of_one_le_left' h₁)

private theorem product_sum (L P e E : ℝ≥0∞) : P * L + e * E ≤ (P + e) * (L + E) := by
  rw [add_mul,mul_add,mul_add]
  exact add_le_add le_self_add le_add_self

private theorem scalar_sum {C₀ C : ℝ≥0∞} (h₀ : C₀ ≤ C) (h₁ : 1 ≤ C) (L P e E : ℝ≥0∞) :
    C₀ * L * P + e * E ≤ C * (P + e) * (L + E) := by
  rw [mul_assoc C]
  exact (first_sum h₀ h₁).trans (mul_le_mul_right (product_sum L P e E) _)

private theorem number_le {k : ℕ} (hk : k ≤ 90) :
    (k:ℝ≥0∞) * ENNReal.ofReal (4 * Real.pi) ≤ ENNReal.ofReal bilinearConstant := by
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h : (k:ℝ) ≤ 90 := by exact_mod_cast hk
  rw [bilinearConstant]
  nlinarith [Real.pi_pos]

private theorem array_sum (L P e E : ℝ≥0∞) :
    18 * (ENNReal.ofReal (4 * Real.pi) * L * P + e * E) +
      72 * (ENNReal.ofReal (4 * Real.pi) * L * P + e * E) ≤
        ENNReal.ofReal bilinearConstant * (P * L + e * E) := by
  have h₀ : (90:ℝ≥0∞) * ENNReal.ofReal (4 * Real.pi) ≤ ENNReal.ofReal bilinearConstant := by
    exact_mod_cast number_le (k := 90) le_rfl
  have h₁ : (90:ℝ≥0∞) ≤ ENNReal.ofReal bilinearConstant := by
    refine le_trans (le_mul_of_one_le_right' (ENNReal.one_le_ofReal.mpr ?_)) h₀
    linarith [Real.pi_gt_three]
  calc _ = 90 * ENNReal.ofReal (4 * Real.pi) * (P * L) + 90 * (e * E) := by ring
    _ ≤ ENNReal.ofReal bilinearConstant * (P * L) + ENNReal.ofReal bilinearConstant * (e * E) :=
        add_le_add (mul_le_mul_left h₀ _) (mul_le_mul_left h₁ _)
    _ = _ := (mul_add _ _ _).symm

private theorem electric_sum (m P : ℝ≥0∞) : 16 * (ENNReal.ofReal (4 * Real.pi) * m * P) ≤
    ENNReal.ofReal bilinearConstant * P * m := by
  have h₀ : (16:ℝ≥0∞) * ENNReal.ofReal (4 * Real.pi) ≤ ENNReal.ofReal bilinearConstant := by
    exact_mod_cast number_le (k := 16) (by norm_num)
  calc _ = 16 * ENNReal.ofReal (4 * Real.pi) * (P * m) := by ring
    _ ≤ ENNReal.ofReal bilinearConstant * (P * m) := mul_le_mul_left h₀ _
    _ = _ := (mul_assoc _ _ _).symm

namespace Prefix

variable {Q : PrefixChoices p} {M d ε : ℝ} (N : Prefix.{u} Q M d ε)

/-- `A = curl B + E₀` in the independent entries. -/
theorem pairs_split (a : Fin 3 × Pair) (z : ChartPoint) : N.record.datum.geometry.pairs a z =
    curlArray (N.record.datum.geometry.d N.record.potentials) a z + N.record.remainder a z :=
  (add_sub_cancel (curlArray (N.record.datum.geometry.d N.record.potentials) a z)
    (N.record.datum.geometry.pairs a z)).symm

variable (X : ∀ a : Fin 3 × Pair, N.record.datum.geometry.RadialData (N.record.potentials a))

/-- The scalar constant. -/
theorem scalar_constant : N.record.datum.R.Φ N.record.length.1 le_rfl (some .b8') ≤
    ENNReal.ofReal bilinearConstant *
      (ENNReal.ofReal (∑ a, (X a).budget) + N.record.remainderNorm) := by
  have h₁ : 1 ≤ ENNReal.ofReal bilinearConstant := ENNReal.one_le_ofReal.mpr one_le_bilinearConstant
  rcases eq_or_ne N.record.remainderNorm ⊤ with he | he
  · rw [he,add_top,ENNReal.mul_top (zero_lt_one.trans_le h₁).ne']
    exact le_top
  let P : ℝ≥0∞ := ENNReal.ofReal (∑ a, (X a).budget)
  let k : ℝ≥0 := (ENNReal.ofReal bilinearConstant * (P + N.record.remainderNorm)).toNNReal
  have hk : (k:ℝ≥0∞) = ENNReal.ofReal bilinearConstant * (P + N.record.remainderNorm) :=
    ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,he⟩))
  refine le_trans ?_ hk.le
  refine (N.record.datum.R.premise_iff N.record.length.1 le_rfl).mp fun ψ hψ => ?_
  obtain ⟨f,hf,ht,hF,hE⟩ := full_test N.record.datum N.record.length.1 hψ.1
  refine ht.trans_le ((scalar_bound N.record.datum.geometry N.record.potential_labels X
    (fun σ θ z hz => N.slope_two σ θ hz) N.field_comparison
      (fun a => (N.record.remainder_smooth a).continuousOn) (fun a z _ => N.pairs_split a z)
        hf hF hE).trans ?_)
  have h₀ : ENNReal.ofReal (4 * Real.pi) ≤ ENNReal.ofReal bilinearConstant := by
    simpa only [Nat.cast_one,one_mul] using number_le (k := 1) (by norm_num)
  rw [hk]
  exact scalar_sum h₀ h₁ _ _ _ _

/-- The products with the connection. -/
theorem connection_products {J E : ℝ≥0∞}
    (hA : N.record.ArrayBounds N.record.datum.framed.pairs J E)
    (hd : N.record.ArrayBounds (N.record.datum.framed.d N.record.potentials) J E)
    (hT : N.record.ArrayBounds (N.record.datum.framed.dt N.record.potentials) J E) :
    N.record.datum.R.Φ N.record.length.1 le_rfl (some .b5) +
      N.record.datum.R.Φ N.record.length.1 le_rfl (some .b6) ≤
        ENNReal.ofReal bilinearConstant * (ENNReal.ofReal (∑ a, (X a).budget) * J +
          N.record.remainderNorm * E) := by
  have h₂ : ∀ σ θ, ∀ z ∈ slab N.record.S, N.record.datum.geometry.phases.slope σ θ z ≤ 2 :=
    fun σ θ z hz => N.slope_two σ θ hz
  have hE (a) : ContinuousOn (N.record.remainder a) (slab N.record.S) :=
    (N.record.remainder_smooth a).continuousOn
  have h₅ := transport_bound N.record.datum.geometry N.record.potential_labels X h₂
    N.field_comparison hE (fun a z _ => N.pairs_split a z) hA.screen hA.leaf
  have h₆ := potential_bound N.record.datum.geometry N.record.potential_labels X h₂
    N.field_comparison hE (fun a z _ => N.pairs_split a z) (P := N.record.potentialMatrix)
      (fun l κ => funext fun y => N.record.potentialMatrix_pair l κ y) hd.screen hT.screen
        hd.leaf hT.leaf
  have e₅ := (N.record.datum.R.S.framed_transport N.record.datum.R.label).trans
    (N.record.datum.R.S.Φ_b5 N.record.datum.R.phases.fixed N.record.length.1 le_rfl).symm
  have e₆ := (N.record.datum.R.S.framed_potential N.record.datum.R.label N.record.potential.smooth
    fun a z _ => N.record.potentialMatrix_pair a.1 a.2 z).trans
      (N.record.potential.Φ_b6 N.record.datum.R.phases.fixed N.record.length.1 le_rfl).symm
  exact (add_le_add (e₅.symm.trans_le h₅) (e₆.symm.trans_le h₆)).trans (array_sum _ _ _ _)

/-- The product with the electric part of the curvature. -/
theorem electric_product : N.record.datum.R.Φ N.record.length.1 le_rfl (some .b7) ≤
    ENNReal.ofReal bilinearConstant * ENNReal.ofReal (∑ a, (X a).budget) *
      ENNReal.ofReal (M*ε) := by
  have h₇ := electric_bound N.record.datum.geometry N.record.potential_labels X
    (fun σ θ z hz => N.slope_two σ θ hz)
      (fun σ θ a => N.record.datum.bounds.b2 σ θ a 0 ⟨le_rfl,N.record.length.1⟩)
        (P := N.record.potentialMatrix)
          (fun l κ => funext fun y => N.record.potentialMatrix_pair l κ y)
  have e₇ := (N.record.datum.R.S.framed_electric N.record.datum.R.label N.record.potential.smooth
    fun a z _ => N.record.potentialMatrix_pair a.1 a.2 z).trans
      (N.record.potential.Φ_b7 N.record.datum.R.phases.fixed N.record.length.1 le_rfl).symm
  exact (e₇.symm.trans_le h₇).trans (electric_sum _ _)

end Prefix

/-- **Lemma** `st:fd180-2:bilinear`. The constant is a fixed number, chosen before all parameters,
and the budgets are the numbers `p_U` of the entries. The values J, E and `e_rem` are in `[0,∞]`, so
that a finite remainder is not needed. -/
theorem bilinear_improvement {Q : PrefixChoices p} {M d ε : ℝ} (N : Prefix.{u} Q M d ε)
    (X : ∀ a : Fin 3 × Pair, N.record.datum.geometry.RadialData (N.record.potentials a)) :
    N.record.datum.R.Φ N.record.length.1 le_rfl (some .b8') ≤ ENNReal.ofReal bilinearConstant *
      (ENNReal.ofReal (∑ a, (X a).budget) + N.record.remainderNorm) ∧
    (∀ J E : ℝ≥0∞, N.record.ArrayBounds N.record.datum.framed.pairs J E →
      N.record.ArrayBounds (N.record.datum.framed.d N.record.potentials) J E →
      N.record.ArrayBounds (N.record.datum.framed.dt N.record.potentials) J E →
      N.record.datum.R.Φ N.record.length.1 le_rfl (some .b5) +
        N.record.datum.R.Φ N.record.length.1 le_rfl (some .b6) ≤
          ENNReal.ofReal bilinearConstant * (ENNReal.ofReal (∑ a, (X a).budget) * J +
            N.record.remainderNorm * E)) ∧
    N.record.datum.R.Φ N.record.length.1 le_rfl (some .b7) ≤ ENNReal.ofReal bilinearConstant *
      ENNReal.ofReal (∑ a, (X a).budget) * ENNReal.ofReal (M*ε) :=
  ⟨N.scalar_constant X,fun _ _ hA hd hT => N.connection_products X hA hd hT,N.electric_product X⟩

end Curvature.NormalRecord
