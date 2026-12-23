import Curvature.LowReference.Prefix.EllipticPotential
import Curvature.LowReference.Prefix.LeafBounds
import Curvature.ProductSlab.Sources.MixedRules
import Curvature.Recovery.ArrayDual.Data
import Curvature.Strategy.PrefixInputs.Bounds

/-!
# Potential, forcing and collar data on the fields of a normal record

For `st:fd180-2:elliptic`. Every normal record satisfies the requirements of
`st:fm154-4:potential-data` and `st:fd171-2:data` on its own product and frame, except for the chart
bounds at the elliptic tolerances. The bootstrap bounds (B3) and (B4) give `TA` and the temporal
connection, and the stored lapse sum gives the lapse and the acceleration `a = d log n`. The
potential is the normalized potential of the record. The collar data hold for every record.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.NormalRecord.Record

open Bel (ChartPoint)
open Connection (lower)
open DivCurl (arrayNorm)
open Harmonic (X volumeMeasure)
open Initial.Annulus (Parameters)
open LeafHessian (HessianData)
open LowReference (HomogeneousField IsPotential JetData homogeneous_iff)
open Optical.Lapse
open Optical.Lapse.Framed (len)
open Strategy (Pair)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

/-! ### The fields of every record -/

/-- The comparison `I/2 ≤ g ≤ 2I` on the slab. -/
theorem comparison_two : ∀ z ∈ slab N.S, ∀ v, (2:ℝ)⁻¹ * ‖v‖^2 ≤ N.datum.framed.g z v v ∧
    N.datum.framed.g z v v ≤ 2 * ‖v‖^2 := fun z hz v => N.comparable hz.1 z.2 v

/-- The defect `1 - n(t)` lies in the homogeneous energy space at every time. -/
theorem homogeneous_lapse :
    ∀ t ∈ Icc 0 N.S, HomogeneousField fun x : X => 1 - N.datum.framed.n (t,x) := by
  obtain ⟨w,hw,hv,-⟩ := N.outputs.path
  obtain ⟨u,-,hu⟩ := Strategy.Selected.homogeneous_path N.datum.framed hw hv
  exact fun t ht => homogeneous_iff.mpr ⟨u t,hu t ht⟩

/-- **Definition** `st:fm180-5:jet-data` with `Λ = 2` on the product and the frame of the record. -/
def jetData : JetData N.S 2 where
  toFramed := N.datum.framed
  time := N.normalData.time
  one := one_le_two
  lapse := N.outputs.lapse
  comparison := N.comparison_two
  vacuum := N.normalData.vacuum
  maximal := N.normalData.maximal
  coulomb := N.normalData.coulomb
  energy := N.homogeneous_lapse
  cover := N.datum.collars

/-- The potential of the record with the first internal index raised is a potential of the collar
data. -/
theorem jetData_potential :
    IsPotential N.jetData.toFramed fun i z => lower (N.potentialMatrix i z) :=
  N.potentialMatrix_weak

/-- The derivative `TA` is a subarray of the full derivative in (B3). -/
theorem rate_le : N.datum.framed.mixed ⊤ 2 (N.datum.framed.dt N.datum.framed.pairs) ≤
    ENNReal.ofReal N.q.m := by
  refine (Fields.mixed_mono fun z hz => ?_).trans (split_le N.datum.connection_bounds.spatial).2
  refine le_of_eq_of_le (congrArg arrayNorm (funext fun a => ?_)) (arrayNorm_injective
    (φ := fun a : Fin 3 × Pair => ((0 : Fin 4),a)) (fun a b h => (Prod.mk.inj h).2)
      fun a => N.datum.framed.full N.datum.framed.pairs a z)
  have he : N.datum.framed.e 0 z = N.datum.framed.T z := N.datum.framed.adapted z hz
  change fderivWithin ℝ (N.datum.framed.pairs a) (slab N.S) z (N.datum.framed.T z) =
    fderivWithin ℝ (N.datum.framed.pairs a) (slab N.S) z (N.datum.framed.e 0 z)
  rw [he]

/-- The five norms of the temporal connection that remain in (B4) after the first two. -/
theorem temporal_low : let B := N.datum.framed
    B.mixed ⊤ 3 (B.d B.pairs₀) + B.mixed ⊤ (3/2) (B.d (B.d B.pairs₀)) + B.mixed 2 ⊤ B.pairs₀ +
      B.mixed 2 (42/13) (B.dt B.pairs₀) + B.mixed 2 (14/9) (B.d (B.dt B.pairs₀)) ≤
        ENNReal.ofReal N.q.m := by
  intro B
  have h : B.mixed ⊤ 4 B.pairs₀ + B.mixed ⊤ 2 (B.d B.pairs₀) + B.mixed 2 ⊤ B.pairs₀ +
      B.mixed ⊤ 3 (B.d B.pairs₀) + B.mixed ⊤ (3/2) (B.d (B.d B.pairs₀)) +
        B.mixed 2 (42/13) (B.dt B.pairs₀) + B.mixed 2 (14/9) (B.d (B.dt B.pairs₀)) ≤
      ENNReal.ofReal N.q.m := N.datum.bounds.b4
  refine le_trans (le_of_le_of_eq (le_add_self (b := B.mixed ⊤ 4 B.pairs₀ +
    B.mixed ⊤ 2 (B.d B.pairs₀))) ?_) h
  ring

/-- The seven norms of the lapse and the acceleration, each at most the stored critical sum. -/
structure LapseNorms (b : ℝ≥0∞) : Prop where
  gradient : N.datum.framed.mixed ⊤ 2 (N.datum.framed.ds N.datum.framed.n) ≤ b
  sup : (⨆ z ∈ slab N.S, ENNReal.ofReal (len (N.datum.framed.ds N.datum.framed.n) z)) ≤ b
  hessian_two : N.datum.framed.mixed ⊤ 2
    (N.datum.framed.hessArray fun z => Real.log (N.datum.framed.n z)) ≤ b
  hessian_three : N.datum.framed.mixed ⊤ 3
    (N.datum.framed.hessArray fun z => Real.log (N.datum.framed.n z)) ≤ b
  rate_two : N.datum.framed.mixed ⊤ 2 N.datum.framed.rateArray ≤ b
  rate_three : N.datum.framed.mixed ⊤ 3 N.datum.framed.rateArray ≤ b
  ambient : N.datum.framed.ambientSize ≤ b

theorem lapse_norms : N.LapseNorms (ENNReal.ofReal (L.exterior.C * N.q.m)) := by
  have ha : 0 ≤ L.exterior.C * N.q.m :=
    mul_nonneg (zero_le_one.trans L.exterior.one_le_C) N.q.m_pos.le
  have H (t : ℝ) (ht : t ∈ Icc 0 N.S) := N.datum.framed.critical_parts (N.outputs.slice t ht)
  have hl : ContDiffOn ℝ ∞ (fun z => Real.log (N.datum.framed.n z)) (slab N.S) :=
    N.datum.framed.lapse_smooth.log fun z hz => (N.datum.framed.n_pos hz).ne'
  have hs {z : ℝ≥0∞} (h : ∀ t ∈ Icc 0 N.S, N.datum.framed.sliceNorm (N.datum.framed.hessianLength
      fun z => Real.log (N.datum.framed.n z)) z t ≤ ENNReal.ofReal (L.exterior.C * N.q.m)) :
      N.datum.framed.mixed ⊤ z (N.datum.framed.hessArray fun z => Real.log (N.datum.framed.n z)) ≤
        ENNReal.ofReal (L.exterior.C * N.q.m) := Fields.mixed_top_of_leaf fun t ht => by
    have h' := h t ht
    rw [N.datum.framed.sliceNorm_eq ht] at h'
    rw [Fields.leafSize,N.datum.framed.leaf_volume ht]
    exact (N.datum.framed.hessian_bound ht hl ha h').le
  have hr {z : ℝ≥0∞} (h : ∀ t ∈ Icc 0 N.S, N.datum.framed.sliceNorm N.datum.framed.rateLength z t ≤
      ENNReal.ofReal (L.exterior.C * N.q.m)) : N.datum.framed.mixed ⊤ z N.datum.framed.rateArray ≤
        ENNReal.ofReal (L.exterior.C * N.q.m) := Fields.mixed_top_of_leaf fun t ht => by
    have h' := h t ht
    rw [N.datum.framed.sliceNorm_eq ht] at h'
    rw [Fields.leafSize,N.datum.framed.leaf_volume ht]
    exact h'
  refine ⟨Fields.mixed_top_of_leaf fun t ht => (N.slope_le ht).1,
    iSup₂_le fun z hz => ENNReal.ofReal_le_ofReal ((N.slope_le hz.1).2 z.2),
    hs fun t ht => (H t ht).log_two,hs fun t ht => (H t ht).log_three,
    hr fun t ht => (H t ht).temporal_two,hr fun t ht => (H t ht).temporal_three,?_⟩
  rw [Framed.ambientSize,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
  refine essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_)
  have h := (H t ht).ambient
  rw [N.datum.framed.sliceNorm_eq ht] at h
  change eLpNorm (fun x => ReferenceLapse.ambientLength N.datum.framed.product (t,x)) 2
    (N.datum.framed.leaf t) ≤ _
  rw [N.datum.framed.leaf_volume ht]
  exact h

/-! ### The data at given elliptic parameters -/

/-- The conclusions of `st:fd180-2:elliptic` which depend on the elliptic parameters: the comparison
constant is two, the chart data (D1), (D2), (D3) hold on every leaf in the original labels and in
the frame of the record, and `L` is large compared with the constant of the stored lapse sum. -/
structure EllipticBounds (P : PotentialParameters) : Prop where
  two : P.Λ = 2
  charts : ∀ {t : ℝ} (ht : t ∈ Icc 0 N.S), HessianData cartesian (N.normalData.leafBasis ht)
    (N.normalData.leaf_riemannian ht) P.R P.K P.γ P.β
  large : 4 * L.exterior.C ≤ P.L

variable {N} {P : PotentialParameters}

private theorem EllipticBounds.scaled (H : N.EllipticBounds P) {n : ℝ} (h : n ≤ 4) :
    n * (L.exterior.C * N.q.m) ≤ P.L * N.q.m := by
  have hC : 0 ≤ L.exterior.C := zero_le_one.trans L.exterior.one_le_C
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h hC).trans H.large)
    N.q.m_pos.le

/-- **Definition** `st:fm154-4:potential-data` at the size `m = Mε` on the fields of the record. The
potential is the normalized potential of the record in the original labels. -/
def EllipticBounds.potentialData (H : N.EllipticBounds P) : PotentialData P N.S N.q.m where
  toNormalData := N.normalData
  charts := H.charts
  comparison := by
    rw [H.two]
    exact N.comparison_two
  lapse := N.outputs.lapse
  gradient := by
    have ha : 0 ≤ L.exterior.C * N.q.m :=
      mul_nonneg (zero_le_one.trans L.exterior.one_le_C) N.q.m_pos.le
    refine (add_le_ofReal ha ha N.lapse_norms.gradient N.lapse_norms.sup).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact (two_mul _).symm.trans_le (H.scaled (by norm_num))
  rate := N.rate_le
  energy := N.homogeneous_lapse
  cover := N.datum.collars
  B := N.potentialMatrix
  smooth_B := N.potentialMatrix_smooth
  skew := fun i z _ α β => N.potentialMatrix_skew i z α β
  potential := N.potentialMatrix_weak

/-- **Definition** `st:fd171-2:data` at `(2,2L)` on the fields of the record. -/
def EllipticBounds.forcingData (H : N.EllipticBounds P) : LowForcingData 2 (2*P.L) N.S N.q.m where
  toNormalData := N.normalData
  one_le_Λ := one_le_two
  one_le_L := by linarith [P.one_le_L]
  small := N.sizes.2.2.2.2.1.trans N.unit
  comparison := N.comparison_two
  lapse := N.outputs.lapse
  rate := N.rate_le
  temporal_low := N.temporal_low
  acceleration_low := by
    have ha : 0 ≤ L.exterior.C * N.q.m :=
      mul_nonneg (zero_le_one.trans L.exterior.one_le_C) N.q.m_pos.le
    have h := N.lapse_norms
    have h2 := add_nonneg ha ha
    have h3 := add_nonneg h2 ha
    have h4 := add_nonneg h3 ha
    have h5 := add_nonneg h4 ha
    have h6 := add_nonneg h5 ha
    refine (add_le_ofReal h6 ha (add_le_ofReal h5 ha (add_le_ofReal h4 ha (add_le_ofReal h3 ha
      (add_le_ofReal h2 ha (add_le_ofReal ha ha h.gradient h.sup) h.hessian_two) h.hessian_three)
        h.rate_two) h.rate_three) h.ambient).trans (ENNReal.ofReal_le_ofReal ?_)
    have h₄ := H.scaled (n := 4) le_rfl
    linarith

/-- All data have the product, the frame and the normal datum of the record. -/
theorem EllipticBounds.same_fields (H : N.EllipticBounds P) :
    H.potentialData.toNormalData = N.normalData ∧ H.forcingData.toNormalData = N.normalData ∧
      N.jetData.toFramed = N.datum.framed ∧ H.potentialData.B = N.potentialMatrix :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- The independent entries of the potential are the ones of the record in the labels. -/
theorem EllipticBounds.potential_entry (H : N.EllipticBounds P) (a : Fin 3 × Pair)
    (z : ChartPoint) :
    H.potentialData.B a.1 z a.2.val.1 a.2.val.2 = N.B a (N.product z) :=
  N.potentialMatrix_pair a.1 a.2 z

end Curvature.NormalRecord.Record
