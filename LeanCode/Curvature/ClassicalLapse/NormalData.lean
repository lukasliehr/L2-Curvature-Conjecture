import Curvature.ClassicalLapse.NormalData.Datum
import Curvature.Introduction.Development.Slabs.Basic
import Curvature.Introduction.Development.Shift

/-!
# Normal data on a closed time cut with the same labels

Lemma `st:fe198-1:normal-data`. The real time variable is
translated by the lower face. Both pullbacks are computed on
the original label manifold and agree on the entire cut.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf ambient)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

universe u
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

open Temporal (shiftedClock shiftedCharts shiftedManifold)
open TimeCut (Cut restricted leafCharts leafManifold)

section Transfer
variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
    [FiniteDimensional ℝ E'] {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ N]
    {L : Time.Domain} {f : BilinearField I' N} {u : N → ℝ} {G : ℝ × D.M → N}
    [∀ s : L, ChartedSpace X (Leaf L u s)]
    [∀ s : L, IsManifold S ∞ (Leaf L u s)]

theorem label_cut_fields (B : Temporal.Space I' f L u)
    (Q : Temporal.Parametrization I' f L u G) (T : d.space.CutMap B)
    (τ : L) (he : ∀ x, T.map (G (τ.val,x)) = F ((T.index τ).val,x)) :
    Q.metric τ.val = d.product.metric (T.index τ).val ∧
    Q.second B τ.val = d.product.second d.space (T.index τ).val := by
  have ha : T.leaf τ ∘ Q.map τ = d.product.map (T.index τ) :=
    funext fun x => Subtype.ext ((T.leaf_val τ (Q.map τ x)).trans (he x))
  constructor
  · rw [Q.metric_pullback B,d.product.metric_pullback d.space,← T.metric,
      IsometricPullback.induced_comp (Q.map_smooth B τ) (T.leaf τ).contMDiff,ha]
  · rw [Q.second_pullback B,d.product.second_pullback d.space,← T.second,
      IsometricPullback.induced_comp (Q.map_smooth B τ) (T.leaf τ).contMDiff,ha]

end Transfer

set_option maxHeartbeats 900000 in
theorem normal_data_cut (hd : d.Smooth) (v w : J) (hvw : v.val < w.val) :
    let K := Time.Domain.closedInterval hvw
    let hK : K.carrier ⊆ J.carrier := J.connected.out v.property w.property
    let hs : IsLeast K.carrier v.val := isLeast_Icc hvw.le
    let C := TimeCut.restrict d.space (K := K) hK
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (K := K) (J := J.toDomain) hK
    letI := leafManifold (t := t) (K := K) (J := J.toDomain) hK
    letI := shiftedCharts (t := restricted t K) hs
    letI := shiftedManifold (t := restricted t K) hs
    let u := shiftedClock (restricted t K) v.val
    let L := K.rebase hs
    L.carrier = Icc 0 (w.val-v.val) ∧
    ∃ (ι' : D.M → Cut t K) (G : ℝ × D.M → Cut t K)
      (d' : Development (d.labelledDatum v) R L (C.metric g) u ι' G),
      d'.Smooth ∧ Temporal.ProductConclusion R (C.metric g) L.toDomain u ⟨0,L.zero⟩ ι' G ∧
      (∀ x, (ι' x).val = F (v.val,x)) ∧
      (∀ p : Cut t K, d'.product.homeo.symm p = (d'.space.time p,d.product.label p.val)) ∧
      ∀ τ : L, (∀ x, (G (τ.val,x)).val = F (v.val+τ.val,x)) ∧
        d'.product.metric τ.val = d.product.metric (v.val+τ.val) ∧
        d'.product.second d'.space τ.val = d.product.second d.space (v.val+τ.val) ∧
        d'.labelLapse τ.val = d.labelLapse (v.val+τ.val) ∧
        ∀ x, d'.product.mean d'.space τ x = 0 := by
  intro K hK hs C u L
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K) (J := J.toDomain) hK
  letI := leafManifold (t := t) (K := K) (J := J.toDomain) hK
  letI := shiftedCharts (t := restricted t K) hs
  letI := shiftedManifold (t := restricted t K) hs
  constructor
  · ext y
    change v.val ≤ v.val + y ∧ v.val + y ≤ w.val ↔ 0 ≤ y ∧ y ≤ w.val - v.val
    constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
  obtain ⟨ι',G,d',hd',hp,hι,hG,hinv,_⟩ := d.shift (D' := d.labelledDatum v)
    hd K hK (s := v) hs (d.slice v) (d.product.metric_pullback d.space v).symm
    (d.product.second_pullback d.space v).symm
  have he (τ : L) (x : D.M) : (G (τ.val,x)).val = F (v.val+τ.val,x) := by
    exact (hG τ x).trans (congrArg (fun y => F (v.val+τ.val,y)) ((d.slice v).symm_apply_apply x))
  refine ⟨ι',G,d',hd',hp,hι,?_,?_⟩
  · intro p
    rw [hinv]
    exact congrArg (Prod.mk (d'.space.time p)) ((d.slice v).symm_apply_apply _)
  · intro τ
    let B := C.temporalSpace d.space hK
    let T := (C.cutMap d.space d.product hK).trans (B.shiftMap hs)
    have h := d.label_cut_fields d'.space d'.product T τ (he τ)
    refine ⟨he τ,h.1,h.2,?_,d'.mean_zero τ⟩
    funext x
    exact (B.shifted_lapse v.val (G (τ.val,x))).trans
      ((C.lapse d.space.slab.metric d.space.slab.clock _).trans
        (congrArg (lapse I g t) (he τ x)))

end Curvature.Development
