import Curvature.Optical.FixedFace.Broad.TurnFields
import Curvature.Strategy.FaceRecords.Broad.CapTurn

/-!
# The initial directional bounds of a face record

For `st:fd152-2:angular`. On an initial section and for a round unit vector `w` the cap bounds of
the record give `|d_ωV[w]| ≤ √Λ C`, `|d_ωb[w]| ≤ Cε` and
`‖Π(d_ωχ[w])Π‖₂ + ‖Π(d_ωζ[w])‖₂ ≤ Cε`. The two norms are intrinsic on the section, so they can be
computed in the graph labels of the cap rows and used in the angular labels of the broad inputs.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold Topology Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional.FaceRecords

open Angular (Space Sphere planeAt)
open Dispersive (angularD)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.AngularGeometry (direction one two)
open Optical.Cylinder (domain)
open Optical.FixedFace (FaceDirection ordinaryThreshold)
open Optical.InitialCap (areaNorm pull)
open Optical.Lapse (slab)
open Optical.NormalData (Event Sign Ψ)
open Optical.NormalizedPhase (AngularBasis label)
open Optical.Bootstrap.CapFields (half)
open Sharp.Frame (SlabField)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S d : ℝ} {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes} {k : RecordConstants} {I : Inputs P D hs S d z} (F : FaceRecords k I)

/-! ### The two projected derivatives in the graph labels -/

include F in
/-- The norms of `Π(d_ωχ[w])Π` and `Π(d_ωζ[w])` on an initial section. -/
theorem turn_rows (σ : Sign) (θ : Sphere) (v : ℝ) {w : planeAt θ} (hw : ‖w‖ = 1) :
    capNorm I.transported σ θ v 2 (chiTurnField I.transported σ θ w) +
      capNorm I.transported σ θ v 2 (zetaTurnField I.transported σ θ w) ≤
        ENNReal.ofReal (k.initial * D.d.η.toReal) := by
  have ha : max (32 * z.m) z.η ∈ Icc (0:ℝ) 1 :=
    ⟨z.η_mem.1.le.trans (le_max_right _ _),max_le F.unit z.unit⟩
  have hm : (1 + 2 * √2) * z.m ≤ max (32 * z.m) z.η :=
    (mul_le_mul_of_nonneg_right array_factor z.m_mem.1.le).trans (le_max_left _ _)
  set C := I.fixedCharts F.normal.comparison ha hm F.threshold (F.labels.graphChart σ θ)
    (F.labels.graph σ θ) (fun _ => rfl) (F.comparison.graph σ θ) F.comparison.one le_rfl with hCd
  have H : I.FaceLink F.normal.comparison ha hm (F.labels.graphChart σ θ) C v :=
    I.fixedCharts_link F.normal.comparison ha hm F.threshold (F.labels.graphChart σ θ)
      (F.labels.graph σ θ) (fun _ => rfl) (F.comparison.graph σ θ) F.comparison.one le_rfl v
  have h₁ : C.Slices (chiTurnField I.transported σ θ w)
      (FixedFace.sliced (chiTurnField I.transported σ θ w)) :=
    H.opposite.slices_sliced (FixedFace.PhaseFields.dchi_tensor
      (B := I.lapseData F.normal.comparison ha hm) (I.transported.phase σ) θ (direction θ w))
  have h₂ : C.Slices (zetaTurnField I.transported σ θ w)
      (FixedFace.sliced (zetaTurnField I.transported σ θ w)) :=
    H.opposite.slices_sliced (FixedFace.PhaseFields.dzeta_tensor
      (B := I.lapseData F.normal.comparison ha hm) (I.transported.phase σ) θ (direction θ w))
  have hn {r : ℕ} {G : Bootstrap.Field r} {U : SlabField 0 r} (h : ∀ y, G y = U (0,y))
      (q : ℝ≥0∞) : areaNorm ((C.plane v I.full_interval).P 0) q G =
        (C.plane v I.full_interval).cap U q := by
    rw [areaNorm,funext h]
    rfl
  have h₃ := hn (H.graph_bilinear
    (B := fun x => pull (InitialCap.delta (capArrays I.transported σ).chi θ x w)
      ((capArrays I.transported σ).proj θ x)) h₁
        fun x X Y => chiTurn_array I.transported σ θ w x X Y) 2
  have h₄ := hn (H.graph_covector
    (α := fun x => (InitialCap.delta (capArrays I.transported σ).zeta θ x w).comp
      ((capArrays I.transported σ).proj θ x)) h₂
        fun x X => zetaTurn_array I.transported σ θ w x X) 2
  have h₅ := H.cap (fun _ hq => H.length_field h₁ hq) 2
  have h₆ := H.cap (fun _ hq => H.length_field h₂ hq) 2
  have hP : ∀ y, ((C.plane v I.full_interval).P 0).matrix y =
      (F.labels.graphChart σ θ).sectionMatrix (0,(v,y)) := fun y =>
    I.fixedCharts_matrix F.normal.comparison ha hm F.threshold (F.labels.graphChart σ θ)
      (F.labels.graph σ θ) (fun _ => rfl) (F.comparison.graph σ θ) F.comparison.one le_rfl v
        I.full_interval (left_mem_Icc.mpr I.full_interval.1.le) y
  have hr := (F.caps.rows σ θ v ((C.plane v I.full_interval).P 0) hP).angular w hw
  rw [h₅,h₆,← h₃,← h₄]
  refine le_trans ?_ hr
  exact (add_le_add (areaNorm_le_half _ _) le_rfl).trans (le_add_of_nonneg_right (zero_le))

/-! ### The directions of the broad inputs -/

section Direction
variable {Λ a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hm : (1 + 2 * √2) * z.m ≤ a)
    (hc : Compared I.toFramed Λ) {K h : ℝ} (hK : 9 * 2^6 ≤ K)
    (ht : a ≤ Lapse.provisionalThreshold Λ) (hh : h ≤ 1/1000) (hb : k.broad * z.η ≤ h)
    (hC : k.cap * z.η ≤ h) (hK' : 2 * k.face ≤ K) (hk : k.broad ≤ K) (h₁ : 16 * z.m ≤ a)
    (h₂ : z.η ≤ a) (hc₀ : h + √a ≤ ordinaryThreshold K Λ) (σ : Sign) {θ : Sphere}
    (b : AngularBasis θ) (v : ℝ) {w : planeAt θ} (hw : ‖w‖ = 1)

/-- The face `{v_σ = v}` of the broad inputs of the record with a round unit vector `w`. -/
def direction : FaceDirection K Λ S h a where
  toBroadInputs := F.broadInputs ha hm hc hK ht hh hb hC hK' hk h₁ h₂ hc₀
  σ := σ
  θ := θ
  level := v
  a := b
  v := w
  unit := hw

local notation "𝓙" => F.direction ha hm hc hK ht hh hb hC hK' hk h₁ h₂ hc₀ σ b v hw

theorem direction_wave : (𝓙).wave = I.transported.phase σ := rfl

/-- `W = d_ωV[w]` with the normal of the transported phase. -/
theorem direction_W {q : Event} (hq : q ∈ slab S) :
    (𝓙).W q = (0,angularD (fun ν => I.transported.V σ q ν) θ w) := by
  have hV : (fun ν => (𝓙).P.V ((𝓙).U (𝓙).σ) q ν) = fun ν => I.transported.V σ q ν :=
    funext fun ν => (I.uniformDatum hc).product_V hq.1 ν
  have h := (𝓙).W_eq hq
  rw [hV] at h
  exact h

/-- `p = d_ωb[w]` with the null lapse of the transported phase. -/
theorem direction_p {q : Event} (hq : q ∈ slab S) :
    (𝓙).p q = angularD (fun ν => I.transported.b σ q ν) θ w := by
  have hV : (fun ν => (𝓙).P.b ((𝓙).U (𝓙).σ) q ν) = fun ν => I.transported.b σ q ν :=
    funext fun ν => (I.uniformDatum hc).product_b hq.1 ν
  have h := (𝓙).p_eq hq
  rw [hV] at h
  exact h

/-- `|W(0)|_g ≤ √Λ C`. -/
theorem initial_W (x : Space) : (𝓙).length .W (0,x) ≤ √Λ * k.initial := by
  have hq : ((0:ℝ),x) ∈ slab S := ⟨zero_time I.transported,mem_univ x⟩
  have hΛ : 0 ≤ Λ := zero_le_one.trans hc.one_le
  set V := angularD (fun ν => I.transported.V σ (0,x) ν) θ with hVd
  have h₃ : ‖V w‖ ≤ k.initial := by
    have h := V.le_opNorm w
    rw [hw,mul_one] at h
    exact h.trans (F.caps.normal_turn σ θ x)
  have h₄ : (𝓙).slab.product.metric (0,x) ((𝓙).W (0,x)) ((𝓙).W (0,x)) = I.g (0,x) (V w) (V w) := by
    rw [F.direction_W ha hm hc hK ht hh hb hC hK' hk h₁ h₂ hc₀ σ b v hw hq]
    change I.toFramed.metric (0,x) _ _ = _
    rw [Lapse.Fields.metric_apply,mul_zero,zero_add]
  have h₅ : I.g (0,x) (V w) (V w) ≤ Λ * k.initial ^ 2 := (hc (0,x) hq (V w)).2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₃ 2) hΛ)
  refine (Real.sqrt_le_sqrt (h₄.trans_le h₅)).trans (le_of_eq ?_)
  rw [Real.sqrt_mul hΛ,Real.sqrt_sq (zero_le_one.trans k.one_initial)]

/-- `|p(0)| ≤ Cε`. -/
theorem initial_p (x : Space) : (𝓙).length .p (0,x) ≤ k.initial * D.d.η.toReal := by
  have hq : ((0:ℝ),x) ∈ slab S := ⟨zero_time I.transported,mem_univ x⟩
  have h₃ : |angularD (fun ν => I.transported.b σ (0,x) ν) θ w| ≤ k.initial * D.d.η.toReal := by
    have h := (angularD (fun ν => I.transported.b σ (0,x) ν) θ).le_opNorm w
    rw [hw,mul_one] at h
    exact h.trans (F.caps.pointwise σ θ x).2.1
  refine le_trans (le_of_eq ?_) h₃
  exact congrArg abs (F.direction_p ha hm hc hK ht hh hb hC hK' hk h₁ h₂ hc₀ σ b v hw hq)

/-- `‖Π(d_ωχ[w])Π‖₂ + ‖Π(d_ωζ[w])‖₂ ≤ Cε` on the initial section in the angular labels. -/
theorem initial_fields : (𝓙).capNorm 2 .C + (𝓙).capNorm 2 .Z ≤
    ENNReal.ofReal (k.initial * D.d.η.toReal) := by
  have H := F.slab_link ha hm hc hK ht hh hb hC σ b v
  have h₃ : (𝓙).leaf.cap (𝓙).faceC 2 = (𝓙).capNorm 2 .C := by
    have h : (fun y : R₂ => (𝓙).leaf.length (𝓙).faceC (0,y)) =
        fun y => (𝓙).length .C ((𝓙).point (0,y)) :=
      funext fun y => (𝓙).faceC_length ⟨zero_time I.transported,mem_univ y⟩
    rw [Optical.PlaneEnergy.cap,h]
    rfl
  have h₄ : (𝓙).leaf.cap (𝓙).faceZ 2 = (𝓙).capNorm 2 .Z := by
    have h : (fun y : R₂ => (𝓙).leaf.length (𝓙).faceZ (0,y)) =
        fun y => (𝓙).length .Z ((𝓙).point (0,y)) :=
      funext fun y => (𝓙).faceZ_length ⟨zero_time I.transported,mem_univ y⟩
    rw [Optical.PlaneEnergy.cap,h]
    rfl
  have h₅ := H.cap (G := chiTurnField I.transported σ θ w) (U := (𝓙).faceC)
    (fun q hq => ((𝓙).faceC_length hq).symm) 2
  have h₆ := H.cap (G := zetaTurnField I.transported σ θ w) (U := (𝓙).faceZ)
    (fun q hq => ((𝓙).faceZ_length hq).symm) 2
  rw [← h₃,← h₄]
  refine le_trans (le_of_eq ?_) (F.turn_rows σ θ v hw)
  rw [h₅,h₆]
  rfl

end Direction

end Curvature.Strategy.Provisional.FaceRecords
