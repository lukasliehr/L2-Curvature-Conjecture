import Curvature.LowReference.Forcing.LapseInput
import Curvature.LowReference.Prefix.LeafBounds
import Curvature.ProductSlab.Sources.Correction

/-!
# Field (a) of the low intrinsic fields of a normal record

For Lemma `st:fd179-1:lapse`. On every leaf the vacuum budget, the slice bounds of the connection
and the stored critical sum of the lapse bound the geometric terms, the curvature, the arrays of `A`
and the derivatives of the lapse by `Cm`. The seven terms of (B4) at the bound `C_A M m²` and the
pointwise bound of `A₀` give all norms of `A₀`, the sixth one between the fourth and the supremum.
The factor `√2` passes from the independent entries to the full arrays.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.LowReference.JetData

open Bel (ChartPoint)
open DivCurl (arrayNorm)
open Harmonic (X volumeMeasure)
open Optical.Lapse
open Optical.Lapse.Framed (incl_slab len)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Recovery (accelerationField connectionField curvatureField lapseField secondField single
  spatialField temporalField)
open ReferenceLapse (tensorH1)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A₂" => Aggregation.CapInputs.hilbertModel
local notation "S₃" => 𝓘(ℝ,X)

variable {S Λ : ℝ} {D : JetData S Λ}

/-! ### Sums over exponents -/

section Meets

variable {κ κ' : Type*} [Fintype κ] [Fintype κ'] {W : D.times × X → κ → ℝ}
  {U : κ' → ChartPoint → ℝ} {s : D.framedProduct.J} {p q r l : ℝ≥0∞} {y : ℝ≥0∞}

/-- The norm of an intersection of two spaces with equal bounds. -/
theorem meet_two (h₁ : D.framedProduct.slab.leaves.slice p W s ≤ y)
    (h₂ : D.framedProduct.slab.leaves.slice q W s ≤ y) :
    D.framedProduct.slab.leaves.meet W [p,q] s ≤ 2 * y :=
  (add_le_add h₁ (add_le_add h₂ le_rfl)).trans_eq (show y + (y + 0) = 2 * y by ring)

private theorem meet_three (h₁ : D.framedProduct.slab.leaves.slice p W s ≤ y)
    (h₂ : D.framedProduct.slab.leaves.slice q W s ≤ y)
    (h₃ : D.framedProduct.slab.leaves.slice r W s ≤ y) :
    D.framedProduct.slab.leaves.meet W [p,q,r] s ≤ 3 * y :=
  (add_le_add h₁ (meet_two h₂ h₃)).trans_eq (by ring)

private theorem meet_four (h₁ : D.framedProduct.slab.leaves.slice p W s ≤ y)
    (h₂ : D.framedProduct.slab.leaves.slice q W s ≤ y)
    (h₃ : D.framedProduct.slab.leaves.slice r W s ≤ y)
    (h₄ : D.framedProduct.slab.leaves.slice l W s ≤ y) :
    D.framedProduct.slab.leaves.meet W [p,q,r,l] s ≤ 4 * y :=
  (add_le_add h₁ (meet_three h₂ h₃ h₄)).trans_eq (by ring)

theorem root_le : ENNReal.ofReal √2 ≤ 2 := by
  rw [← ENNReal.ofReal_ofNat 2]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨zero_le_two,by norm_num⟩)

/-- A full array costs at most twice the bound of the independent entries on a leaf. -/
theorem Doubled.slice_le (h : D.Doubled W U) (hU : D.toFramed.leafSize s.val p U ≤ y) :
    D.framedProduct.slab.leaves.slice p W s ≤ 2 * y :=
  (h.slice p s).trans_le (mul_le_mul' root_le hU)

/-- A full array costs at most twice the bound of the independent entries in a mixed norm. -/
theorem Doubled.mixed_le (h : D.Doubled W U) (hU : D.toFramed.mixed q p U ≤ y) :
    D.framedProduct.slab.leaves.mixed q p W ≤ 2 * y :=
  (h.mixed q p).trans_le (mul_le_mul' root_le hU)

end Meets

/-! ### The norms on one leaf -/

variable (D) in
/-- The separate norms on the leaf at the time `t` that enter field (a). Those that are linear in
the size are at most `x` and those of `A₀` at most `z`. -/
structure LeafNorms {t : ℝ} (ht : t ∈ Icc 0 S) (x z : ℝ≥0∞) : Prop where
  budget : D.toFramed.Budget ht x
  pairs_two : D.toFramed.leafSize t 2 D.toFramed.pairs ≤ x
  full : D.toFramed.leafSize t 2 (D.toFramed.full D.toFramed.pairs) ≤ x
  slope : ∀ q : ℝ≥0∞, 2 ≤ q → D.toFramed.leafSize t q (D.toFramed.ds D.n) ≤ x
  acceleration : ∀ q : ℝ≥0∞, 2 ≤ q → D.toFramed.leafSize t q D.toFramed.a ≤ x
  rate : D.toFramed.leafSize t 3 D.toFramed.rateArray ≤ x
  rate_two : D.toFramed.leafSize t 2 (D.toFramed.ds (D.dT D.n)) ≤ x
  rate_three : D.toFramed.leafSize t 3 (D.toFramed.ds (D.dT D.n)) ≤ x
  temporal_four : D.toFramed.leafSize t 4 D.toFramed.pairs₀ ≤ z
  temporal_six : D.toFramed.leafSize t 6 D.toFramed.pairs₀ ≤ z
  gradient_two : D.toFramed.leafSize t 2 (D.toFramed.d D.toFramed.pairs₀) ≤ z
  gradient_three : D.toFramed.leafSize t 3 (D.toFramed.d D.toFramed.pairs₀) ≤ z
  second : D.toFramed.leafSize t (3/2) (D.toFramed.d (D.toFramed.d D.toFramed.pairs₀)) ≤ z
  order : z ≤ x

variable {s : D.framedProduct.J} {x z : ℝ≥0∞} {η : ℝ}

/-- The gradient of the acceleration is an array of entries of the gradient of `A₀`. -/
theorem gradient_acceleration {t : ℝ} (ht : t ∈ Icc 0 S) (q : ℝ≥0∞) :
    D.toFramed.leafSize t q (D.toFramed.d D.toFramed.a) ≤
      D.toFramed.leafSize t q (D.toFramed.d D.toFramed.pairs₀) := by
  refine Fields.leafSize_mono ht fun y hy => ?_
  let φ (a : Fin 3 × Fin 3) : Fin 3 × Strategy.Pair := (a.1,⟨(0,a.2.succ),a.2.succ_pos⟩)
  have hφ : Function.Injective φ := fun a b h => by
    have h₁ : a.1 = b.1 := congrArg (fun c : Fin 3 × Strategy.Pair => c.1) h
    have h₂ : a.2.succ = b.2.succ := congrArg (fun c : Fin 3 × Strategy.Pair => c.2.val.2) h
    exact Prod.ext h₁ (Fin.succ_injective _ h₂)
  have h : (fun a => D.toFramed.d D.toFramed.a a y) =
      fun a => -((fun c => D.toFramed.d D.toFramed.pairs₀ c y) ∘ φ) a := funext fun a =>
    (D.toFramed.ds_congr hy (fun _ hz => D.toFramed.a_pair hz a.2) a.1).trans
      (D.toFramed.ds_neg (D.toFramed.pairs₀_smooth _) hy a.1)
  refine (congrArg arrayNorm h).trans_le ?_
  rw [arrayNorm_neg]
  exact arrayNorm_injective hφ _

/-- The norms of all four connection matrices. -/
theorem connection_slice (q : ℝ≥0∞) (hq : 1 ≤ q) {y : ℝ≥0∞}
    (h₀ : D.toFramed.leafSize s.val q D.toFramed.pairs₀ ≤ y)
    (h₁ : D.toFramed.leafSize s.val q D.toFramed.pairs ≤ y) :
    D.framedProduct.slab.leaves.slice q (connectionField D.euclidean) s ≤ 6 * y := by
  have hs : √2 ≤ (3/2:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := D.slice_bound (W := connectionField D.euclidean)
    (U := Sum.elim D.toFramed.pairs₀ D.toFramed.pairs) (c := 3) (by norm_num) (fun p => ?_) q s
  · refine h.trans ?_
    rw [ENNReal.ofReal_ofNat]
    refine (mul_le_mul_right (Fields.leafSize_elim
      (.of_continuous fun i => (D.toFramed.pairs₀_smooth i).continuousOn)
      (.of_continuous fun i => (D.toFramed.pairs_smooth i).continuousOn) s.property hq) 3).trans ?_
    exact (mul_le_mul_right (add_le_add h₀ h₁) 3).trans_eq (by ring)
  · have h := D.connection_length p
    rw [D.temporal_doubled p,D.spatial_doubled p] at h
    have h₂ : arrayNorm (D.pulled D.toFramed.pairs₀ p) ≤
        arrayNorm (D.pulled (Sum.elim D.toFramed.pairs₀ D.toFramed.pairs) p) :=
      (len_elim_le D.toFramed.pairs₀ D.toFramed.pairs (incl p)).1
    have h₃ : arrayNorm (D.pulled D.toFramed.pairs p) ≤
        arrayNorm (D.pulled (Sum.elim D.toFramed.pairs₀ D.toFramed.pairs) p) :=
      (len_elim_le D.toFramed.pairs₀ D.toFramed.pairs (incl p)).2
    have h₄ := mul_le_mul_of_nonneg_right hs
      (DivCurl.arrayNorm_nonneg (D.pulled D.toFramed.pairs₀ p))
    have h₅ := mul_le_mul_of_nonneg_right hs
      (DivCurl.arrayNorm_nonneg (D.pulled D.toFramed.pairs p))
    linarith

/-- The sum of field (a) on one leaf. -/
theorem LeafNorms.leaf_sum (H : D.LeafNorms s.property x z) (hη : ENNReal.ofReal η ≤ x) :
    D.framedProduct.slab.geometricSize η 0 s +
      tensorH1 (D.euclidean.spatial (D.framedProduct.slab.level s))
        (Tensor.ofFormField (D.euclidean.leafK S₃ (D.framedProduct.leaf s))) +
      D.framedProduct.slab.leaves.meet (secondField D.euclidean) [3,6] s +
      D.framedProduct.slab.leaves.slice 2 (curvatureField D.euclidean) s +
      D.framedProduct.slab.leaves.meet (spatialField D.euclidean) [2,3,6] s +
      D.framedProduct.slab.leaves.slice 2
        (Recovery.full D.euclidean (spatialField D.euclidean)) s +
      D.framedProduct.slab.leaves.meet (connectionField D.euclidean) [4,6] s +
      D.framedProduct.slab.leaves.meet (accelerationField D.euclidean) [2,3,6,⊤] s +
      D.framedProduct.slab.leaves.slice 3
        (Recovery.grad D.euclidean (accelerationField D.euclidean)) s +
      D.framedProduct.slab.leaves.slice 3
        (Recovery.time D.euclidean (accelerationField D.euclidean)) s +
      D.framedProduct.slab.leaves.meet (Recovery.grad D.euclidean (single
        (Curvature.lapse A₂ (Aggregation.CapInputs.hilbertMetric D.slabMetric)
          (cutClock D.times)))) [2,⊤] s +
      D.framedProduct.slab.leaves.meet
        (Recovery.grad D.euclidean (lapseField D.euclidean)) [2,3] s ≤ 38 * x := by
  have hB := H.budget
  obtain ⟨h₁,h₂⟩ := D.product_sizes s η
  have a₁ : D.framedProduct.slab.geometricSize η 0 s ≤ 3 * x := by
    refine h₁.trans_le ((add_le_add hη (add_le_add hB.ricci hB.d_second)).trans_eq ?_)
    ring
  have a₂ : tensorH1 (D.euclidean.spatial (D.framedProduct.slab.level s))
      (Tensor.ofFormField (D.euclidean.leafK S₃ (D.framedProduct.leaf s))) ≤ 2 * x := by
    refine h₂.trans_le ((Framed.tensorH1_le _ _).trans
      ((add_le_add hB.second_two hB.d_second).trans_eq ?_))
    ring
  have hk (q : ℝ≥0∞) : D.framedProduct.slab.leaves.slice q (secondField D.euclidean) s =
      eLpNorm (Green.LogLapse.K (D.toFramed.leaf_riemannian s.property)
        (D.toFramed.leafK s.val)) q (volumeMeasure (D.toFramed.leaf_riemannian s.property)) := by
    rw [D.second_pulled,D.slice_pulled,Fields.leafSize,D.toFramed.leaf_volume s.property]
    exact congrArg (eLpNorm · q _) (funext fun y => (D.toFramed.K_eq s.property y).symm)
  have a₃ := meet_two (W := secondField D.euclidean) ((hk 3).trans_le hB.second_three)
    ((hk 6).trans_le hB.second_six)
  have a₄ : D.framedProduct.slab.leaves.slice 2 (curvatureField D.euclidean) s ≤ x :=
    (D.slice_same (D.curvature_length) 2 s).trans_le hB.curvature
  have a₅ := meet_three (D.spatial_doubled.slice_le (s := s) H.pairs_two)
    (D.spatial_doubled.slice_le hB.pairs_three) (D.spatial_doubled.slice_le hB.pairs_six)
  have a₆ := D.spatial_full.slice_le (s := s) H.full
  have h₄ : D.toFramed.leafSize s.val 4 D.toFramed.pairs ≤ x := Fields.leafSize_between
    (.of_continuous fun i => (D.toFramed.pairs_smooth i).continuousOn) s.property (by norm_num)
      (by norm_num) (by norm_num) hB.pairs_three hB.pairs_six
  have a₇ := meet_two (D.connection_slice 4 (by norm_num) (H.temporal_four.trans H.order) h₄)
    (D.connection_slice 6 (by norm_num) (H.temporal_six.trans H.order) hB.pairs_six)
  have ha (q : ℝ≥0∞) (hq : 2 ≤ q) :
      D.framedProduct.slab.leaves.slice q (accelerationField D.euclidean) s ≤ x := by
    rw [D.acceleration_pulled,D.slice_pulled]
    exact H.acceleration q hq
  have a₈ := meet_four (ha 2 le_rfl) (ha 3 (by norm_num)) (ha 6 (by norm_num)) (ha ⊤ le_top)
  have a₉ : D.framedProduct.slab.leaves.slice 3
      (Recovery.grad D.euclidean (accelerationField D.euclidean)) s ≤ x := by
    rw [D.acceleration_pulled,D.grad_pulled D.toFramed.a_smooth,D.slice_pulled]
    exact (D.gradient_acceleration s.property 3).trans (H.gradient_three.trans H.order)
  have b₁ : D.framedProduct.slab.leaves.slice 3
      (Recovery.time D.euclidean (accelerationField D.euclidean)) s ≤ x := by
    rw [D.acceleration_pulled,D.time_pulled D.toFramed.a_smooth,D.slice_pulled]
    exact H.rate
  have hn (q : ℝ≥0∞) (hq : 2 ≤ q) : D.framedProduct.slab.leaves.slice q
      (Recovery.grad D.euclidean (single (Curvature.lapse A₂
        (Aggregation.CapInputs.hilbertMetric D.slabMetric) (cutClock D.times)))) s ≤ x := by
    rw [D.lapse_pulled,D.grad_pulled fun _ => D.toFramed.lapse_smooth]
    exact (D.slice_same (D.gradient_unit D.n) q s).trans_le (H.slope q hq)
  have ht (q : ℝ≥0∞) (hq : D.toFramed.leafSize s.val q (D.toFramed.ds (D.dT D.n)) ≤ x) :
      D.framedProduct.slab.leaves.slice q
        (Recovery.grad D.euclidean (lapseField D.euclidean)) s ≤ x := by
    rw [D.lapseField_pulled,
      D.grad_pulled fun _ => D.toFramed.dT_smooth D.toFramed.lapse_smooth]
    exact (D.slice_same (D.gradient_unit (D.dT D.n)) q s).trans_le hq
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (add_le_add (add_le_add a₁ a₂) a₃) a₄) a₅) a₆) a₇) a₈) a₉) b₁)
      (meet_two (hn 2 le_rfl) (hn ⊤ le_top)))
        (meet_two (ht 2 H.rate_two) (ht 3 H.rate_three))).trans_eq ?_
  ring

/-- The sum of the norms of `A₀` on one leaf. -/
theorem LeafNorms.temporal_sum (H : D.LeafNorms s.property x z) :
    D.framedProduct.slab.leaves.meet (temporalField D.euclidean) [4,6] s +
      D.framedProduct.slab.leaves.meet
        (Recovery.grad D.euclidean (temporalField D.euclidean)) [2,3] s +
      D.framedProduct.slab.leaves.slice (3/2)
        (Recovery.jet D.euclidean 2 (temporalField D.euclidean)) s ≤ 10 * z := by
  refine (add_le_add (add_le_add
    (meet_two (D.temporal_doubled.slice_le H.temporal_four)
      (D.temporal_doubled.slice_le H.temporal_six))
    (meet_two (D.temporal_gradient.slice_le H.gradient_two)
      (D.temporal_gradient.slice_le H.gradient_three)))
    (D.temporal_second.slice_le H.second)).trans_eq ?_
  ring

end Curvature.LowReference.JetData

namespace Curvature.NormalRecord.Record

open Initial.Annulus (Parameters)
open LowReference (ProductEstimates)
open Optical.Lapse
open Optical.Lapse.Framed (len)
open Strategy (Pair)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

section Temporal

variable {L : Low p} {μ : Multipliers L} {ε : ℝ} {N : Record.{u} μ ε} {CA : ℝ}

/-- The seven norms of (B4) in the original labels at the bound `C_A M m²`. -/
theorem LapseInput.temporal (H : N.LapseInput CA) : let B := N.datum.framed
    B.mixed ⊤ 4 B.pairs₀ + B.mixed ⊤ 2 (B.d B.pairs₀) + B.mixed 2 ⊤ B.pairs₀ +
      B.mixed ⊤ 3 (B.d B.pairs₀) + B.mixed ⊤ (3/2) (B.d (B.d B.pairs₀)) +
      B.mixed 2 (42/13) (B.dt B.pairs₀) + B.mixed 2 (14/9) (B.d (B.dt B.pairs₀)) ≤
    ENNReal.ofReal (CA * μ.M * N.q.m ^ 2) :=
  Strategy.Slab.framed_b4 (𝒯 := N.datum.R.phases.fixed) N.datum.R.label H.b4

end Temporal

/-- The separate norms on every leaf, at both caps too. The linear ones are at most
`(h + C_A M)m` and those of `A₀` at most `C_A M m²`, where `h` depends on the low choices only. -/
theorem leaf_norms (L : Low p) : ∃ h : ℝ, 1 ≤ h ∧ ∀ {μ : Multipliers L} {ε : ℝ}
    (N : Record.{u} μ ε) {CA : ℝ}, 1 ≤ CA → N.LapseInput CA → ∀ {t : ℝ} (ht : t ∈ Icc 0 N.S),
      N.jetData.LeafNorms ht (ENNReal.ofReal ((h + CA * μ.M) * N.q.m))
        (ENNReal.ofReal (CA * μ.M * N.q.m ^ 2)) := by
  obtain ⟨b,hb,h⟩ := vacuum_budget
  have hk : 1 ≤ L.exterior.C := L.exterior.one_le_C
  refine ⟨b + 2 * L.exterior.C,by linarith,fun {μ ε} N {CA} hA H t ht => ?_⟩
  let B := N.datum.framed
  have hm₀ : 0 < N.q.m := N.q.m_pos
  have hm : N.q.m ≤ 1 := N.sizes.2.2.2.2.1.trans N.unit
  have hAM : 1 ≤ CA * μ.M := one_le_mul_of_one_le_of_one_le hA μ.one_le_M
  have hq : CA * μ.M * N.q.m ^ 2 ≤ CA * μ.M * N.q.m :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have hsup : CA * N.q.m ^ 2 ≤ CA * μ.M * N.q.m ^ 2 := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by linarith) μ.one_le_M) (sq_nonneg _)
  have hmb : N.q.m ≤ b * N.q.m := le_mul_of_one_le_left hm₀.le hb
  have hkm : 0 < L.exterior.C * N.q.m := mul_pos (by linarith) hm₀
  have hAm : 0 < CA * μ.M * N.q.m := mul_pos (by linarith) hm₀
  have up {a : ℝ} (ha : a ≤ b * N.q.m + 2 * (L.exterior.C * N.q.m) + CA * μ.M * N.q.m) :
      ENNReal.ofReal a ≤ ENNReal.ofReal ((b + 2 * L.exterior.C + CA * μ.M) * N.q.m) :=
    ENNReal.ofReal_le_ofReal (ha.trans_eq (by ring))
  have hC := B.critical_parts (N.outputs.slice t ht)
  have hr : B.leafSize t 3 B.rateArray ≤ ENNReal.ofReal (L.exterior.C * N.q.m) := by
    have h' := hC.temporal_three
    rw [B.sliceNorm_eq ht] at h'
    rw [Fields.leafSize,B.leaf_volume ht]
    exact h'
  have hd {q : ℝ≥0∞} (h' : B.sliceNorm (B.gradientLength (B.dT B.n)) q t ≤
      ENNReal.ofReal (L.exterior.C * N.q.m)) :
      B.leafSize t q (B.ds (B.dT B.n)) ≤ ENNReal.ofReal (L.exterior.C * N.q.m) := by
    rw [B.sliceNorm_eq ht] at h'
    rw [Fields.leafSize,B.leaf_volume ht]
    exact (B.differential_bound ht (B.dT_smooth B.lapse_smooth) hkm.le h').le
  obtain ⟨h₀,-⟩ := split_le H.temporal
  obtain ⟨h₀,-⟩ := split_le h₀
  obtain ⟨h₀,h₅⟩ := split_le h₀
  obtain ⟨h₀,h₄⟩ := split_le h₀
  obtain ⟨h₀,-⟩ := split_le h₀
  obtain ⟨h₁,h₂⟩ := split_le h₀
  have c₀ (i : Pair) : ContinuousOn (B.pairs₀ i) (slab N.S) := (B.pairs₀_smooth i).continuousOn
  have c₁ (i : Fin 3 × Pair) : ContinuousOn (B.d B.pairs₀ i) (slab N.S) :=
    (B.d_smooth B.pairs₀_smooth i).continuousOn
  have c₂ (i : Fin 3 × Fin 3 × Pair) : ContinuousOn (B.d (B.d B.pairs₀) i) (slab N.S) :=
    (B.d_smooth (B.d_smooth B.pairs₀_smooth) i).continuousOn
  have hfour := (B.metricFamily.leafSize_le c₀ (by norm_num) ht).trans h₁
  have htop : B.leafSize t ⊤ B.pairs₀ ≤ ENNReal.ofReal (CA * μ.M * N.q.m ^ 2) := by
    rw [Fields.leafSize,eLpNorm_exponent_top]
    refine eLpNormEssSup_le_of_ae_bound (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (H.sup (t,x) ⟨ht,mem_univ x⟩).trans hsup
  exact {
    budget := Framed.budget_parts ((h N.normalData hm (fun t ht => N.comparable ht) ht).trans
      (up (by linarith)))
    pairs_two := (N.normalData.slice_bounds ht).spatial.trans (up (by linarith))
    full := (B.metricFamily.leafSize_le (fun i => (B.full_smooth B.pairs_smooth i).continuousOn)
      (by norm_num) ht).trans ((split_le N.datum.connection_bounds.spatial).2.trans
        (up (by linarith)))
    slope := fun q hq => (N.lapse_between ht hq).1.trans (up (by linarith))
    acceleration := fun q hq => (N.lapse_between ht hq).2.trans (up (by linarith))
    rate := hr.trans (up (by linarith))
    rate_two := (hd hC.rate_two).trans (up (by linarith))
    rate_three := (hd hC.rate_three).trans (up (by linarith))
    temporal_four := hfour
    temporal_six := Fields.leafSize_between (.of_continuous c₀) ht (z₀ := 4) (by norm_num)
      (by norm_num) le_top hfour htop
    gradient_two := (B.metricFamily.leafSize_le c₁ (by norm_num) ht).trans h₂
    gradient_three := (B.metricFamily.leafSize_le c₁ (by norm_num) ht).trans h₄
    second := (B.metricFamily.leafSize_le c₂ one_le_three_halves ht).trans h₅
    order := up (by linarith) }

/-- Field (a) of `st:fd179-1:low` at the intrinsic size `m = Mε` on every record. The number `h`
depends on the low choices only. -/
theorem product_estimates (L : Low p) : ∃ h : ℝ, 1 ≤ h ∧ ∀ {μ : Multipliers L} {ε : ℝ}
    (N : Record.{u} μ ε) {CA : ℝ}, 1 ≤ CA → N.LapseInput CA → ∀ {K : ℝ},
      38 * (h + CA * μ.M) ≤ K → ProductEstimates N.jetData.framedProduct K N.q.m := by
  obtain ⟨h,hh,hL⟩ := leaf_norms.{u} L
  refine ⟨h,hh,fun {μ ε} N {CA} hA H {K} hK => ?_⟩
  have hm₀ : 0 < N.q.m := N.q.m_pos
  have hAM : 1 ≤ CA * μ.M := one_le_mul_of_one_le_of_one_le hA μ.one_le_M
  have lin : 38 * ENNReal.ofReal ((h + CA * μ.M) * N.q.m) ≤ ENNReal.ofReal (K * N.q.m) := by
    rw [← ENNReal.ofReal_ofNat 38,← ENNReal.ofReal_mul (by norm_num),← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK hm₀.le)
  have quad : 10 * ENNReal.ofReal (CA * μ.M * N.q.m ^ 2) ≤ ENNReal.ofReal (K * N.q.m ^ 2) := by
    rw [← ENNReal.ofReal_ofNat 10,← ENNReal.ofReal_mul (by norm_num),← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hη : ENNReal.ofReal N.q.m ≤ ENNReal.ofReal ((h + CA * μ.M) * N.q.m) :=
    ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hm₀.le (by linarith))
  refine ⟨fun s => ((hL N hA H s.property).leaf_sum hη).trans lin,
    fun s => (hL N hA H s.property).temporal_sum.trans quad,?_⟩
  obtain ⟨h₀,h₇⟩ := split_le H.temporal
  obtain ⟨h₀,h₆⟩ := split_le h₀
  obtain ⟨h₀,-⟩ := split_le h₀
  obtain ⟨h₀,-⟩ := split_le h₀
  obtain ⟨-,h₃⟩ := split_le h₀
  refine le_trans ?_ quad
  refine (add_le_add (add_le_add (N.jetData.temporal_doubled.mixed_le h₃)
    (N.jetData.temporal_time.mixed_le h₆)) (N.jetData.temporal_time_gradient.mixed_le h₇)).trans ?_
  refine le_trans (le_of_eq (?_ : _ = 6 * ENNReal.ofReal (CA * μ.M * N.q.m ^ 2))) ?_
  · ring
  · exact mul_le_mul_left (by norm_num) _

end Curvature.NormalRecord.Record
