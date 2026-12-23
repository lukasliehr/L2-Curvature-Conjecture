import Curvature.NormalRecord.Geometry
import Curvature.ProductSlab.Sources.LowLeaf
import Curvature.Strategy.Selected.Exterior

/-!
# Low coefficients from the cap and the normal field

Lemma `st:fd180-2:leaf-bounds`. The normal record contains the framed normal datum at `m = Mε`. The
vacuum budget and the stored lapse outputs bound the connection, the lapse gradient and the
acceleration on every leaf, at the two caps too, by a constant which depends on the low choices
only. The leaves are complete and `1 - n` is a `C¹` path in the scalar energy space, in the sum norm
and in the gradient norm.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.NormalRecord

open scoped Sobolev.Homogeneous
open Green.LogLapse (R)
open Harmonic (X volumeMeasure)
open Initial.Annulus (Parameters)
open Optical.Lapse
open Sobolev (ScalarEnergy)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

namespace Record

variable {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

/-- The framed normal datum of `st:fm154-4:normal-data` at the size `m`, with the same product,
frame and arrays as the record. -/
abbrev normalData : NormalData N.S N.q.m := N.datum.normalData

theorem normalData_framed : N.normalData.toFramed = N.datum.framed := rfl

/-- The sum of the norms of `A`, `A₀`, `dn` and `a = d log n` on the leaf at the time t. The arrays
of `A` and `A₀` have the independent lowered entries. -/
def lowSum (t : ℝ) : ℝ≥0∞ :=
  let B := N.datum.framed
  B.leafSize t 3 B.pairs + B.leafSize t 4 B.pairs + B.leafSize t 6 B.pairs +
    B.leafSize t 4 B.pairs₀ + B.leafSize t 6 B.pairs₀ + B.leafSize t 3 (B.ds B.n) +
      B.leafSize t 3 B.a + B.leafSize t 4 B.a

/-- The conclusions of `st:fd180-2:leaf-bounds` with the constant `C`. -/
structure LeafBounds (C : ℝ) : Prop where
  complete : ∀ {t : ℝ} (ht : t ∈ Icc 0 N.S), (N.datum.framed.leaf_riemannian ht).LengthComplete
  low : ∀ t ∈ Icc 0 N.S, N.lowSum t ≤ ENNReal.ofReal (C * N.q.m)
  critical : N.datum.framed.criticalMixed N.S ≤ ENNReal.ofReal (C * N.q.m) ∧
    ∀ t ∈ Icc 0 N.S, N.datum.framed.criticalSlice t ≤ ENNReal.ofReal (C * N.q.m)
  ricci : ∀ {t : ℝ} (ht : t ∈ Icc 0 N.S), eLpNorm (R (N.datum.framed.leaf_riemannian ht)) 2
    (volumeMeasure (N.datum.framed.leaf_riemannian ht)) ≤ ENNReal.ofReal (C * N.q.m)
  path : ∃ w : ℝ → ScalarEnergy, ContDiffOn ℝ 1 w (Icc 0 N.S) ∧
    ∀ t ∈ Icc 0 N.S, ScalarEnergy.value (w t) =ᵐ[volume] fun x => 1 - N.datum.framed.n (t,x)
  gradient_path : Strategy.Provisional.HomogeneousPath N.datum.framed

variable {N} {t : ℝ}

/-- The single norms on a leaf. -/
theorem LeafBounds.parts {C : ℝ} (H : N.LeafBounds C) (ht : t ∈ Icc 0 N.S) :
    let B := N.datum.framed
    let a := ENNReal.ofReal (C * N.q.m)
    (B.leafSize t 3 B.pairs ≤ a ∧ B.leafSize t 4 B.pairs ≤ a ∧ B.leafSize t 6 B.pairs ≤ a) ∧
      (B.leafSize t 4 B.pairs₀ ≤ a ∧ B.leafSize t 6 B.pairs₀ ≤ a) ∧
      B.leafSize t 3 (B.ds B.n) ≤ a ∧ B.leafSize t 3 B.a ≤ a ∧ B.leafSize t 4 B.a ≤ a := by
  intro B a
  obtain ⟨h,h₈⟩ := split_le (H.low t ht)
  obtain ⟨h,h₇⟩ := split_le h
  obtain ⟨h,h₆⟩ := split_le h
  obtain ⟨h,h₅⟩ := split_le h
  obtain ⟨h,h₄⟩ := split_le h
  obtain ⟨h,h₃⟩ := split_le h
  obtain ⟨h₁,h₂⟩ := split_le h
  exact ⟨⟨h₁,h₂,h₃⟩,⟨h₄,h₅⟩,h₆,h₇,h₈⟩

variable (N)

/-- The gradient of the lapse is bounded on every leaf in `L²` and pointwise. -/
theorem slope_le (ht : t ∈ Icc 0 N.S) : let B := N.datum.framed
    B.leafSize t 2 (B.ds B.n) ≤ ENNReal.ofReal (L.exterior.C * N.q.m) ∧
      ∀ x : X, Framed.len (B.ds B.n) (t,x) ≤ L.exterior.C * N.q.m := by
  intro B
  have hC : 0 ≤ L.exterior.C * N.q.m :=
    mul_nonneg (zero_le_one.trans L.exterior.one_le_C) N.q.m_pos.le
  have H := B.critical_parts (N.outputs.slice t ht)
  constructor
  · have h := H.gradient_two
    rw [B.sliceNorm_eq ht] at h
    rw [Fields.leafSize,B.leaf_volume ht]
    exact (B.differential_bound ht B.lapse_smooth hC h).le
  · intro x
    rw [← B.differential_len B.lapse_smooth ht x]
    exact (Framed.sliceSup_le_iff ht (B.gradientLength B.n) hC).mp H.gradient_sup x

/-- The acceleration has at most twice the length of the lapse gradient. -/
theorem acceleration_le (ht : t ∈ Icc 0 N.S) (x : X) : let B := N.datum.framed
    Framed.len B.a (t,x) ≤ 2 * Framed.len (B.ds B.n) (t,x) := by
  intro B
  have hz : ((t,x) : Bel.ChartPoint) ∈ slab N.S := ⟨ht,mem_univ x⟩
  refine le_of_eq_of_le ?_ (B.aa_le hz (N.outputs.lapse _ hz).1)
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (B.log_lapse hz i))

/-- The lapse gradient and the acceleration on every leaf in `L^z` with `z ≥ 2`. -/
theorem lapse_between (ht : t ∈ Icc 0 N.S) {z : ℝ≥0∞} (hz : 2 ≤ z) : let B := N.datum.framed
    B.leafSize t z (B.ds B.n) ≤ ENNReal.ofReal (L.exterior.C * N.q.m) ∧
      B.leafSize t z B.a ≤ ENNReal.ofReal (2 * (L.exterior.C * N.q.m)) := by
  intro B
  obtain ⟨h₁,h₂⟩ := N.slope_le ht
  have ha := N.acceleration_le ht
  have hd₀ : BorelArray N.S (B.ds B.n) :=
    .of_continuous fun i => (B.ds_smooth B.lapse_smooth i).continuousOn
  have ha₀ : BorelArray N.S B.a := .of_continuous fun i => (B.a_smooth i).continuousOn
  constructor
  · refine Fields.leafSize_between hd₀ ht two_ne_zero hz le_top h₁ ?_
    rw [Fields.leafSize,eLpNorm_exponent_top]
    refine eLpNormEssSup_le_of_ae_bound (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact h₂ x
  · refine Fields.leafSize_between ha₀ ht two_ne_zero hz le_top ?_ ?_
    · rw [ENNReal.ofReal_mul zero_le_two]
      refine (Fields.leafSize_scale ht zero_le_two fun y hy => ?_).trans (mul_le_mul_right h₁ _)
      obtain ⟨r,x⟩ := y
      exact N.acceleration_le hy.1 x
    · rw [Fields.leafSize,eLpNorm_exponent_top]
      refine eLpNormEssSup_le_of_ae_bound (.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (ha x).trans (mul_le_mul_of_nonneg_left (h₂ x) zero_le_two)

end Record

/-- **Lemma** `st:fd180-2:leaf-bounds`. The constant depends on the low choices only and is chosen
before the multipliers, the size and the record. The framed normal datum at `m` is `N.normalData`,
whose product and frame are those of the record. -/
theorem leaf_bounds (L : Low p) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε), N.LeafBounds C := by
  obtain ⟨b,hb,h⟩ := vacuum_budget
  have hk : 1 ≤ L.exterior.C := L.exterior.one_le_C
  refine ⟨5*(b+L.exterior.C),by linarith,fun {μ ε} N => ?_⟩
  have hm : N.q.m ≤ 1 := N.sizes.2.2.2.2.1.trans N.unit
  have hm₀ : 0 < N.q.m := N.q.m_pos
  have hbm : 0 ≤ b * N.q.m := mul_nonneg (zero_le_one.trans hb) hm₀.le
  have hkm : 0 ≤ L.exterior.C * N.q.m := mul_nonneg (zero_le_one.trans hk) hm₀.le
  have he : 5*(b+L.exterior.C) * N.q.m = 5 * (b * N.q.m) + 5 * (L.exterior.C * N.q.m) := by ring
  have up {a : ℝ} (hab : a ≤ 5 * (b * N.q.m) + 5 * (L.exterior.C * N.q.m)) :
      ENNReal.ofReal a ≤ ENNReal.ofReal (5*(b+L.exterior.C) * N.q.m) :=
    ENNReal.ofReal_le_ofReal (hab.trans_eq he.symm)
  have hcomp (t : ℝ) (ht : t ∈ Icc 0 N.S) := N.comparable ht
  have H {t : ℝ} (ht : t ∈ Icc 0 N.S) := Framed.budget_parts (h N.normalData hm hcomp ht)
  obtain ⟨w,hw,hv,-⟩ := N.outputs.path
  refine ⟨fun ht => ?_,fun t ht => ?_,⟨N.outputs.mixed.trans (up (by linarith)),
    fun t ht => (N.outputs.slice t ht).trans (up (by linarith))⟩,
    fun ht => (H ht).ricci.trans (up (by linarith)),⟨w,hw,hv⟩,
    Strategy.Selected.homogeneous_path N.datum.framed hw hv⟩
  · exact (ComparableCoordinates.complete _ one_le_two (hcomp _ ht)).2.2.2.2
  · let B := N.datum.framed
    have hA : BorelArray N.S B.pairs := .of_continuous fun i => (B.pairs_smooth i).continuousOn
    have a₃ : B.leafSize t 3 B.pairs ≤ ENNReal.ofReal (b * N.q.m) := (H ht).pairs_three
    have a₆ : B.leafSize t 6 B.pairs ≤ ENNReal.ofReal (b * N.q.m) := (H ht).pairs_six
    have a₄ : B.leafSize t 4 B.pairs ≤ ENNReal.ofReal (b * N.q.m) :=
      Fields.leafSize_between hA ht (by norm_num) (by norm_num) (by norm_num) a₃ a₆
    have b₄ : B.leafSize t 4 B.pairs₀ ≤ ENNReal.ofReal (b * N.q.m) := (H ht).temporal_four
    have b₆ : B.leafSize t 6 B.pairs₀ ≤ ENNReal.ofReal (b * N.q.m) := (H ht).temporal_six
    obtain ⟨n₃,c₃⟩ := N.lapse_between ht (z := 3) (by norm_num)
    obtain ⟨-,c₄⟩ := N.lapse_between ht (z := 4) (by norm_num)
    have h2 := add_nonneg hbm hbm
    have h3 := add_nonneg h2 hbm
    have h4 := add_nonneg h3 hbm
    have h5 := add_nonneg h4 hbm
    have h6 := add_nonneg h5 hkm
    have hk₂ := mul_nonneg zero_le_two hkm
    have h7 := add_nonneg h6 hk₂
    refine (add_le_ofReal h7 hk₂ (add_le_ofReal h6 hk₂ (add_le_ofReal h5 hkm (add_le_ofReal h4 hbm
      (add_le_ofReal h3 hbm (add_le_ofReal h2 hbm (add_le_ofReal hbm hbm a₃ a₄) a₆) b₄) b₆) n₃) c₃)
        c₄).trans (up (by linarith))

end Curvature.NormalRecord
