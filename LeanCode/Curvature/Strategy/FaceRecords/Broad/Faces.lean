import Curvature.Strategy.FaceRecords.Broad.Charts
import Curvature.Strategy.FaceRecords.Broad.Turn

/-!
# The faces of the broad inputs from the face records

For `st:fd152-2:angular`, item (iv) of `st:fm114-1:broad-inputs`. In every round basis the chart of
the broad inputs is the angular chart of the record after an isometry of the plane labels. The
broad rows, the flux row and the cap rows do not depend on the chart, and the norm of the
derivatives of the section metric at time zero is the same in every round basis.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold Topology Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional.FaceRecords

open Angular (Space Sphere planeAt)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.FixedFace (BroadInputs FaceInputs faceInputs_iff label_turn ordinaryThreshold turn)
open Optical.NormalData (Event Sign Ψ)
open Optical.NormalizedPhase (AngularBasis label)

variable {S d : ℝ} {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes} {k : RecordConstants} {I : Inputs P D hs S d z} (F : FaceRecords k I) {Λ a : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hm : (1 + 2 * √2) * z.m ≤ a) (hc : Compared I.toFramed Λ) {K h : ℝ}
    (hK : 9 * 2^6 ≤ K) (ht : a ≤ Lapse.provisionalThreshold Λ) (hh : h ≤ 1/1000)
    (hb : k.broad * z.η ≤ h) (hC : k.cap * z.η ≤ h) (σ : Sign) {θ : Sphere} (b : AngularBasis θ)

local notation "𝓠" => F.slabInputs ha hm hc hK ht hh hb hC

/-- The chart of the broad inputs in the basis `b` is the angular chart of the record after the
isometry from `b` to the round basis of the record. -/
theorem slab_round {t : ℝ} (hS : t ∈ Icc 0 S) (q : FaceLabels) : ((𝓠).chart σ b).Φ t q =
    F.labels.angular σ θ t (q.1,turn b (F.labels.round σ θ) q.2) := by
  have h₁ : angularLabels I.transported σ b (t,((𝓠).chart σ b).Φ t q) = q := by
    rw [← F.angular.chart_inverse σ b hS,F.slab_chart ha hm hc hK ht hh hb hC σ b hS]
    exact (F.angular.chart σ b).slices.right t hS q
  have h₂ : (F.labels.angular σ θ t).symm (((𝓠).chart σ b).Φ t q) =
      (q.1,turn b (F.labels.round σ θ) q.2) := by
    rw [F.labels.angular_symm σ θ t hS,angularLabels]
    refine (label (F.labels.round σ θ)).symm_apply_eq.mpr ?_
    rw [← label_turn b (F.labels.round σ θ) q]
    exact ((label b).symm_apply_eq.mp h₁)
  rw [← h₂,(F.labels.angular σ θ t).apply_symm_apply]

include F ha in
/-- The seven cap terms of a face at the size `a ≥ max(16m,η)`. -/
theorem cap_row (hK' : 2 * k.face ≤ K) (h₁ : 16 * z.m ≤ a) (h₂ : z.η ≤ a) (θ : Sphere) (v : ℝ) :
    capRows I.transported σ θ v ≤ ENNReal.ofReal (K*a) := by
  have H := I.fixedCharts_link F.normal.comparison (a := max (32 * z.m) z.η)
    ⟨z.η_mem.1.le.trans (le_max_right _ _),max_le F.unit z.unit⟩
    ((mul_le_mul_of_nonneg_right array_factor z.m_mem.1.le).trans (le_max_left _ _)) F.threshold
    (F.labels.angularChart σ θ) (F.labels.angular σ θ) (fun _ => rfl) (F.face_comparison σ θ)
    k.one_face le_rfl v
  rw [H.cap_rows]
  refine (F.faces σ θ v).caps.trans (ENNReal.ofReal_le_ofReal ?_)
  have h₃ : max (32 * z.m) z.η ≤ 2 * a := max_le (by linarith) (by linarith [ha.1])
  calc k.face * max (32 * z.m) z.η ≤ k.face * (2*a) :=
        mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans k.one_face)
    _ = 2 * k.face * a := by ring
    _ ≤ K * a := mul_le_mul_of_nonneg_right hK' ha.1

/-- The coordinate derivatives of the section metric at time zero. -/
theorem cap_metric (hK' : 2 * k.face ≤ K) (v : ℝ) :
    eLpNorm (((𝓠).chart σ b).initialGradient v) 2 volume ≤ ENNReal.ofReal K := by
  have h := FixedFace.initialGradient_turn ((𝓠).chart σ b)
    (I.fixedCharts F.normal.comparison (a := max (32 * z.m) z.η)
      ⟨z.η_mem.1.le.trans (le_max_right _ _),max_le F.unit z.unit⟩
      ((mul_le_mul_of_nonneg_right array_factor z.m_mem.1.le).trans (le_max_left _ _)) F.threshold
      (F.labels.angularChart σ θ) (F.labels.angular σ θ) (fun _ => rfl) (F.face_comparison σ θ)
      k.one_face le_rfl) (turn b (F.labels.round σ θ)) I.length rfl
    (fun q => F.slab_round ha hm hc hK ht hh hb hC σ b ⟨le_rfl,I.length.le⟩ q) v
  rw [h]
  refine (F.faces σ θ v).metric.trans (ENNReal.ofReal_le_ofReal ?_)
  linarith [k.one_face]

/-- Item (iv) of the broad inputs on every full face. -/
theorem slab_faces (hK' : 2 * k.face ≤ K) (hk : k.broad ≤ K) (h₁ : 16 * z.m ≤ a) (h₂ : z.η ≤ a)
    (v : ℝ) : FaceInputs ((𝓠).chart σ b) v h := by
  have h₀ : 0 ≤ h := (mul_nonneg (zero_le_one.trans k.one_broad) z.η_mem.1.le).trans hb
  refine (faceInputs_iff ⟨h₀,hh⟩).mpr ?_
  exact (F.slab_link ha hm hc hK ht hh hb hC σ b v).ordinary (K₀ := k.broad)
    ⟨k.one_broad,h₀,fun σ θ v => (F.rays σ θ v).trans (ENNReal.ofReal_le_ofReal hb),
      fun σ θ v => (F.energies σ θ v).trans (ENNReal.ofReal_le_ofReal (hb.trans
        (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans k.one_broad) z.η_mem.1.le)))),
      fun σ θ v => (F.shear σ θ v).trans (ENNReal.ofReal_le_ofReal hb)⟩ hh hk h₁ h₂
    (F.cap_row ha σ hK' h₁ h₂ θ v) (F.cap_metric ha hm hc hK ht hh hb hC σ b hK' v)

/-- **The broad inputs of a face record** at the sizes `h` and `ℓ = a`, in the angular labels. -/
def broadInputs (hK' : 2 * k.face ≤ K) (hk : k.broad ≤ K) (h₁ : 16 * z.m ≤ a) (h₂ : z.η ≤ a)
    (hc₀ : h + √a ≤ ordinaryThreshold K Λ) : BroadInputs K Λ S h a where
  toSlabInputs := 𝓠
  faceData σ _ b v := F.slab_faces ha hm hc hK ht hh hb hC σ b hK' hk h₁ h₂ v
  ordinarySmall := hc₀

end Curvature.Strategy.Provisional.FaceRecords
