import Curvature.Strategy.FaceRecords.Broad.Directions

/-!
# One broad angular record at either size

`st:fd152-2:angular`. The constants of the face records, the comparison `Λ` and a sufficiently large
`K` determine a threshold `a`. Every face record with `η ≤ a` and comparison `Λ` gives the broad
inputs at the sizes `Hη` and `ℓ` for all `max(16m,η) ≤ ℓ ≤ 32η`, on the original slab, with the
transported phases and in the angular labels. The initial sections satisfy the directional bounds.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold Topology Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.FixedFace (BroadInputs FaceDirection ordinaryThreshold ordinary_constants turn)
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase (AngularBasis)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-- The constant `H = max(C_br,C_cap)`. -/
def RecordConstants.ray (k : RecordConstants) : ℝ := max k.broad k.cap

theorem RecordConstants.one_ray (k : RecordConstants) : 1 ≤ k.ray :=
  k.one_broad.trans (le_max_left _ _)

/-- The conditions on the constant `K` of the broad inputs. The bound `K ≥ D` of the comparison of
the two charts is not needed. -/
structure RecordConstants.Large (k : RecordConstants) (Λ K : ℝ) : Prop where
  ray : k.ray ≤ K
  numeric : 9 * 2^6 ≤ K
  face : 2 * k.face ≤ K
  normal : √Λ * k.initial ≤ K
  initial : 5 * k.initial ≤ K

/-- The conditions on the sizes `h` and `ℓ` under which a face record gives broad inputs. -/
structure BroadSizes (k : RecordConstants) (z : Sizes) (K Λ h ℓ : ℝ) : Prop where
  large : k.Large Λ K
  mem : ℓ ∈ Icc (0:ℝ) 1
  array : 16 * z.m ≤ ℓ
  size : z.η ≤ ℓ
  threshold : ℓ ≤ Lapse.provisionalThreshold Λ
  small : h ≤ 1/1000
  ray : k.ray * z.η ≤ h
  ordinary : h + √ℓ ≤ ordinaryThreshold K Λ

theorem array_sixteen : 1 + 2 * √2 ≤ (16:ℝ) := by
  have h : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two,by norm_num⟩
  linarith

namespace BroadSizes
variable {k : RecordConstants} {z : Sizes} {K Λ h ℓ : ℝ} (B : BroadSizes k z K Λ h ℓ)
include B

theorem sum : (1 + 2 * √2) * z.m ≤ ℓ :=
  (mul_le_mul_of_nonneg_right array_sixteen z.m_mem.1.le).trans B.array

theorem broad : k.broad * z.η ≤ h :=
  (mul_le_mul_of_nonneg_right (le_max_left _ _) z.η_mem.1.le).trans B.ray

theorem cap : k.cap * z.η ≤ h :=
  (mul_le_mul_of_nonneg_right (le_max_right _ _) z.η_mem.1.le).trans B.ray

theorem broad_le : k.broad ≤ K := (le_max_left _ _).trans B.large.ray

end BroadSizes

variable {S d : ℝ} {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes}

namespace FaceRecords
variable {k : RecordConstants} {I : Inputs P D hs S d z} (F : FaceRecords k I) {Λ K h ℓ : ℝ}
    (hc : Compared I.toFramed Λ) (B : BroadSizes k z K Λ h ℓ)

/-- The broad inputs of a face record. The slab is the one of the record with the size `ℓ` and the
two phases are the transported ones. -/
def broadOf : BroadInputs K Λ S h ℓ :=
  F.broadInputs B.mem B.sum hc B.large.numeric B.threshold B.small B.broad B.cap B.large.face
    B.broad_le B.array B.size B.ordinary

/-- A face `{v_σ = v}` of the broad inputs with a round unit vector `w`. -/
def directionOf (σ : Sign) {θ : Sphere} (b : AngularBasis θ) (v : ℝ) {w : planeAt θ}
    (hw : ‖w‖ = 1) : FaceDirection K Λ S h ℓ :=
  F.direction B.mem B.sum hc B.large.numeric B.threshold B.small B.broad B.cap B.large.face
    B.broad_le B.array B.size B.ordinary σ b v hw

/-- The chart of the broad inputs in the round basis `b` is the angular chart of the record after
the change from `b` to the round basis of the record. -/
theorem broad_chart (σ : Sign) {θ : Sphere} (b : AngularBasis θ) {t : ℝ} (ht : t ∈ Icc 0 S)
    (q : FaceLabels) : ((F.broadOf hc B).chart σ b).Φ t q =
      F.labels.angular σ θ t (q.1,turn b (F.labels.round σ θ) q.2) :=
  F.slab_round B.mem B.sum hc B.large.numeric B.threshold B.small B.broad B.cap σ b ht q

/-- **The initial directional bounds.** -/
theorem broad_initial (σ : Sign) {θ : Sphere} (b : AngularBasis θ) (v : ℝ) {w : planeAt θ}
    (hw : ‖w‖ = 1) :
    (∀ x : Space, (F.directionOf hc B σ b v hw).length .W (0,x) ≤ K) ∧
      (⨆ x : Space, ENNReal.ofReal ((F.directionOf hc B σ b v hw).length .p (0,x))) +
        (F.directionOf hc B σ b v hw).capNorm 2 .C + (F.directionOf hc B σ b v hw).capNorm 2 .Z ≤
          ENNReal.ofReal (K * ℓ) := by
  have hC := zero_le_one.trans k.one_initial
  have hε : 0 ≤ D.d.η.toReal := ENNReal.toReal_nonneg
  have h₁ : k.initial * D.d.η.toReal ≤ k.initial * ℓ :=
    mul_le_mul_of_nonneg_left (I.input.trans B.size) hC
  have h₂ : 5 * k.initial * ℓ ≤ K * ℓ := mul_le_mul_of_nonneg_right B.large.initial B.mem.1
  have h₃ : 0 ≤ k.initial * ℓ := mul_nonneg hC B.mem.1
  have h₄ : 0 ≤ k.initial * D.d.η.toReal := mul_nonneg hC hε
  refine ⟨fun x => (F.initial_W B.mem B.sum hc B.large.numeric B.threshold B.small B.broad B.cap
    B.large.face B.broad_le B.array B.size B.ordinary σ b v hw x).trans B.large.normal,?_⟩
  have h₅ : (⨆ x : Space, ENNReal.ofReal ((F.directionOf hc B σ b v hw).length .p (0,x))) ≤
      ENNReal.ofReal (k.initial * D.d.η.toReal) := iSup_le fun x => ENNReal.ofReal_le_ofReal
    (F.initial_p B.mem B.sum hc B.large.numeric B.threshold B.small B.broad B.cap B.large.face
      B.broad_le B.array B.size B.ordinary σ b v hw x)
  have h₆ := F.initial_fields B.mem B.sum hc B.large.numeric B.threshold B.small B.broad B.cap
    B.large.face B.broad_le B.array B.size B.ordinary σ b v hw
  rw [add_assoc]
  refine (add_le_add h₅ h₆).trans ?_
  rw [← ENNReal.ofReal_add h₄ h₄]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The directional bounds in the essential norms of the initial section. -/
theorem broad_cap (σ : Sign) {θ : Sphere} (b : AngularBasis θ) (v : ℝ) {w : planeAt θ}
    (hw : ‖w‖ = 1) : (F.directionOf hc B σ b v hw).capNorm ⊤ .p +
      ((F.directionOf hc B σ b v hw).capNorm 2 .C + (F.directionOf hc B σ b v hw).capNorm 2 .Z) ≤
        ENNReal.ofReal (K * ℓ) := by
  refine le_trans ?_ (F.broad_initial hc B σ b v hw).2
  rw [add_assoc]
  refine add_le_add ?_ le_rfl
  rw [FaceDirection.capNorm,eLpNorm_exponent_top]
  refine essSup_le_of_ae_le _ (ae_of_all _ fun y => ?_)
  have h := le_iSup (fun x : Space =>
    ENNReal.ofReal ((F.directionOf hc B σ b v hw).length .p (0,x)))
      ((F.directionOf hc B σ b v hw).coords.Φ 0 (v,y))
  exact le_trans (le_of_eq
    (Real.enorm_of_nonneg ((F.directionOf hc B σ b v hw).length_nonneg .p _))) h

end FaceRecords

/-- The threshold of `st:fd152-2:angular`. -/
def RecordConstants.broadThreshold (k : RecordConstants) (Λ K : ℝ) : ℝ :=
  min (Lapse.provisionalThreshold Λ / 32) (min (1/(1000*k.ray))
    (min (ordinaryThreshold K Λ/(2*k.ray)) (ordinaryThreshold K Λ^2/128)))

theorem RecordConstants.broadThreshold_pos (k : RecordConstants) {Λ K : ℝ} (hΛ : 1 ≤ Λ)
    (hK : k.Large Λ K) : 0 < k.broadThreshold Λ K := by
  have hH := zero_lt_one.trans_le k.one_ray
  have hc := (ordinary_constants (k.one_ray.trans hK.ray) hΛ).1
  have hτ := (Lapse.provisionalThreshold_mem hΛ).1
  exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

/-- Below the threshold every admissible size gives the numerical conditions. -/
theorem RecordConstants.sizes (k : RecordConstants) {Λ K : ℝ} (hΛ : 1 ≤ Λ) (hK : k.Large Λ K)
    {z : Sizes} (hz : z.η ≤ k.broadThreshold Λ K) {ℓ : ℝ} (h₁ : max (16 * z.m) z.η ≤ ℓ)
    (h₂ : ℓ ≤ 32 * z.η) : BroadSizes k z K Λ (k.ray * z.η) ℓ := by
  have hH := zero_lt_one.trans_le k.one_ray
  have hc := (ordinary_constants (k.one_ray.trans hK.ray) hΛ).1
  have hτ := Lapse.provisionalThreshold_mem hΛ
  have hη := z.η_mem.1
  obtain ⟨t₁,t⟩ := le_min_iff.mp hz
  obtain ⟨t₂,t⟩ := le_min_iff.mp t
  obtain ⟨t₃,t₄⟩ := le_min_iff.mp t
  have h₃ : ℓ ≤ Lapse.provisionalThreshold Λ := by linarith
  have h₄ : k.ray * z.η ≤ 1/1000 := by
    have h := mul_le_mul_of_nonneg_left t₂ hH.le
    exact h.trans (le_of_eq (by field_simp))
  have h₅ : k.ray * z.η ≤ ordinaryThreshold K Λ/2 := by
    have h := mul_le_mul_of_nonneg_left t₃ hH.le
    exact h.trans (le_of_eq (by field_simp))
  have h₆ : √ℓ ≤ ordinaryThreshold K Λ/2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    calc ℓ ≤ 32 * (ordinaryThreshold K Λ^2/128) := h₂.trans (by linarith)
      _ = (ordinaryThreshold K Λ/2)^2 := by ring
  exact ⟨hK,⟨(hη.le.trans (le_max_right _ _)).trans h₁,h₃.trans hτ.2⟩,(le_max_left _ _).trans h₁,
    (le_max_right _ _).trans h₁,h₃,h₄,le_rfl,by linarith⟩

/-- **Lemma** `st:fd152-2:angular`. The threshold depends on the constants of the records, on `Λ`
and on `K` only. For every record with `η ≤ a` and comparison `Λ` and every `max(16m,η) ≤ ℓ ≤ 32η` the
broad inputs hold at `(K,Λ,S,Hη,ℓ)`, with the slab and the phases of the record, in the angular
labels, and every initial section satisfies the directional bounds. -/
theorem broad_record (k : RecordConstants) {Λ K : ℝ} (hΛ : 1 ≤ Λ) (hK : k.Large Λ K) :
    ∃ a : ℝ, 0 < a ∧ ∀ {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
      {p : Parameters A} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
      {S d : ℝ} {z : Sizes} {I : Inputs P D hs S d z} (F : FaceRecords k I), z.η ≤ a →
      ∀ (hc : Compared I.toFramed Λ) (ℓ : ℝ), max (16 * z.m) z.η ≤ ℓ → ℓ ≤ 32 * z.η →
        ∃ B : BroadSizes k z K Λ (k.ray * z.η) ℓ,
          (F.broadOf hc B).slab.toFramed = I.toFramed ∧
          (∀ (σ : Sign), (F.broadOf hc B).sphere σ = I.transported.phase σ) ∧
          (∀ (σ : Sign) {θ : Sphere} (b : AngularBasis θ), ∀ t ∈ Icc 0 S, ∀ q : FaceLabels,
            ((F.broadOf hc B).chart σ b).Φ t q =
              F.labels.angular σ θ t (q.1,turn b (F.labels.round σ θ) q.2)) ∧
          ∀ (σ : Sign) {θ : Sphere} (b : AngularBasis θ) (v : ℝ) {w : planeAt θ} (hw : ‖w‖ = 1),
            (∀ x : Space, (F.directionOf hc B σ b v hw).length .W (0,x) ≤ K) ∧
            (⨆ x : Space, ENNReal.ofReal ((F.directionOf hc B σ b v hw).length .p (0,x))) +
              (F.directionOf hc B σ b v hw).capNorm 2 .C +
                (F.directionOf hc B σ b v hw).capNorm 2 .Z ≤ ENNReal.ofReal (K * ℓ) :=
  ⟨k.broadThreshold Λ K,k.broadThreshold_pos hΛ hK,fun F hz hc _ h₁ h₂ =>
    ⟨k.sizes hΛ hK hz h₁ h₂,rfl,fun _ => rfl,fun σ _ b _ ht q => F.broad_chart hc _ σ b ht q,
      fun σ _ b v _ hw => F.broad_initial hc _ σ b v hw⟩⟩

end Curvature.Strategy.Provisional
