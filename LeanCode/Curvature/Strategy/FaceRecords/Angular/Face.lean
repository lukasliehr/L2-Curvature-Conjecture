import Curvature.Optical.FixedFace.Broad.FirstAngular
import Curvature.Strategy.FaceRecords.Angular.Restricted
import Curvature.Strategy.FaceRecords.Broad

/-!
# The faces of a record in the angular labels

For `st:fd152-4:angular`. The constants of the face records determine the comparison `Λ = 2e^{2d₀}`,
a constant `K` and a threshold. Below the threshold every face `{v_σ = v}` with a round unit vector
`w` is a face of the broad angular record at the size `ℓ' = max(32m,η)`, in the angular chart of the
prefix. The norms of its magnitudes are the restricted norms of this chart.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold Topology Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.AngularGeometry (ChartNorm weighted)
open Optical.AngularGeometry.PositivePhase
open Optical.FixedFace (FaceDirection TurnLength turn)
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase (AngularBasis)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

namespace RecordConstants
variable (k : RecordConstants)

/-- `K = max(H,9·2⁶,2K_o,√Λ C,5C)`. The comparison `D` of the two charts needs no room in `K`. -/
def size : ℝ :=
  max k.ray (max (9 * 2^6) (max (2 * k.face) (max (√k.normal * k.initial) (5 * k.initial))))

theorem large : k.Large k.normal k.size where
  ray := le_max_left _ _
  numeric := (le_max_left _ _).trans (le_max_right _ _)
  face := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  normal := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)
  initial := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)

theorem one_size : 1 ≤ k.size := k.one_ray.trans k.large.ray

theorem one_normal : 1 ≤ k.normal := NormalGraph.one_le_prefixConstant k.distortion_nonneg

/-- The threshold for `η` in the first angular estimates. -/
def angularThreshold : ℝ := k.broadThreshold k.normal k.size

theorem angularThreshold_pos : 0 < k.angularThreshold := k.broadThreshold_pos k.one_normal k.large

end RecordConstants

/-- `ℓ' = max(32m,η)`. -/
def Sizes.second (z : Sizes) : ℝ := max (32 * z.m) z.η

theorem Sizes.second_le (z : Sizes) : z.second ≤ 32 * z.η :=
  max_le (by linarith [z.m_le]) (by linarith [z.η_mem.1])

theorem Sizes.le_second (z : Sizes) : max (16 * z.m) z.η ≤ z.second :=
  max_le_max (by linarith [z.m_mem.1]) le_rfl

variable {S d : ℝ} {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes} {k : RecordConstants}

theorem RecordConstants.angularSizes (hz : z.η ≤ k.angularThreshold) :
    BroadSizes k z k.size k.normal (k.ray * z.η) z.second :=
  k.sizes k.one_normal k.large hz z.le_second z.second_le

namespace FaceRecords
variable {I : Inputs P D hs S d z} (F : FaceRecords k I) (hz : z.η ≤ k.angularThreshold)
    (σ : Sign) (θ : Sphere) (v : ℝ) {w : planeAt θ} (hw : ‖w‖ = 1)

/-- The face `{v_σ = v}` of a record with a round unit vector `w` in the angular chart. -/
def angularFace : FaceDirection k.size k.normal S (k.ray * z.η) z.second :=
  F.directionOf F.normal.comparison (k.angularSizes hz) σ (F.labels.round σ θ) v hw

/-- The magnitudes use the transported phase of the record. -/
theorem angularFace_wave : (F.angularFace hz σ θ v hw).wave = I.transported.phase σ := rfl

/-- `W = d_ωV[w]` with the normal `V = b∇v_σ` of the transported phase. -/
theorem angularFace_W {q : Event} (hq : q.1 ∈ Icc 0 S) : (F.angularFace hz σ θ v hw).W q =
    (0,Dispersive.angularD (fun ν => I.transported.V σ q ν) θ w) :=
  F.direction_W (k.angularSizes hz).mem (k.angularSizes hz).sum F.normal.comparison k.large.numeric
    (k.angularSizes hz).threshold (k.angularSizes hz).small (k.angularSizes hz).broad
      (k.angularSizes hz).cap k.large.face (k.angularSizes hz).broad_le (k.angularSizes hz).array
        (k.angularSizes hz).size (k.angularSizes hz).ordinary σ (F.labels.round σ θ) v hw
          ⟨hq,mem_univ _⟩

/-- `p = d_ωb[w]` with the null lapse of the transported phase. -/
theorem angularFace_p {q : Event} (hq : q.1 ∈ Icc 0 S) : (F.angularFace hz σ θ v hw).p q =
    Dispersive.angularD (fun ν => I.transported.b σ q ν) θ w :=
  F.direction_p (k.angularSizes hz).mem (k.angularSizes hz).sum F.normal.comparison k.large.numeric
    (k.angularSizes hz).threshold (k.angularSizes hz).small (k.angularSizes hz).broad
      (k.angularSizes hz).cap k.large.face (k.angularSizes hz).broad_le (k.angularSizes hz).array
        (k.angularSizes hz).size (k.angularSizes hz).ordinary σ (F.labels.round σ θ) v hw
          ⟨hq,mem_univ _⟩

theorem turn_self (b : AngularBasis θ) (y : R₂) : turn b b y = y :=
  b.repr.apply_symm_apply y

/-- The face is parametrized by the angular chart of the record. -/
theorem angularFace_point {y : ℝ × R₂} (hy : y.1 ∈ Icc 0 S) :
    (F.angularFace hz σ θ v hw).point y = (F.labels.angularChart σ θ).face v y := by
  have h := F.broad_chart F.normal.comparison (k.angularSizes hz) σ (F.labels.round σ θ) hy (v,y.2)
  rw [turn_self] at h
  exact Prod.ext rfl h

theorem angularFace_magnitude (m : TurnLength) : (F.angularFace hz σ θ v hw).magnitude m =
    (F.labels.angularChart σ θ).magnitude v ((F.angularFace hz σ θ v hw).length m) := by
  classical
  funext y
  by_cases hy : y ∈ (Icc 0 S ×ˢ univ : Set (ℝ × R₂))
  · refine (indicator_of_mem hy _).trans (Eq.trans ?_ (indicator_of_mem hy _).symm)
    exact congrArg (fun q => ENNReal.ofReal ((F.angularFace hz σ θ v hw).length m q))
      (F.angularFace_point hz σ θ v hw hy.1)
  · exact (indicator_of_notMem hy _).trans (indicator_of_notMem hy _).symm

/-- The bulk measure `n dt dA_t` of the face is the one of the angular chart. -/
theorem angularFace_measure : weighted S (F.angularFace hz σ θ v hw).leaf.weight =
    weighted S ((F.labels.angularChart σ θ).bulkDensity v) := by
  have H := F.slab_link (k.angularSizes hz).mem (k.angularSizes hz).sum F.normal.comparison
    k.large.numeric (k.angularSizes hz).threshold (k.angularSizes hz).small
      (k.angularSizes hz).broad (k.angularSizes hz).cap σ (F.labels.round σ θ) v
  have h₁ := H.measure
  have h₂ := FaceChart.weighted_change (Z := id) (c := v) (C' := F.labels.angularChart σ θ)
    continuous_id (fun y hy => (F.angularFace_point hz σ θ v hw hy).symm.trans (H.point y))
  have h₃ : FaceChart.lift (id : R₂ → R₂) = id := rfl
  rw [h₃,Measure.map_id] at h₂
  exact (F.angularFace hz σ θ v hw).measure_eq.trans (h₁.symm.trans h₂)

/-- The norms of the magnitudes on a part of the face are the restricted norms of the angular
chart. -/
theorem angularFace_norm (A : Set (ℝ × R₂)) (N : ChartNorm) (m : TurnLength) :
    (F.angularFace hz σ θ v hw).norm A N m = (F.labels.angularChart σ θ).restricted v A N
      ((F.angularFace hz σ θ v hw).length m) := by
  rw [FaceDirection.norm,FaceChart.restricted,F.angularFace_magnitude hz σ θ v hw]
  exact eval_density (F.angularFace_measure hz σ θ v hw) N _

/-- The size `r = Q(χ) + Q(d) + Q(κ̄) + Q(ζ)` is the first broad row of the record. -/
theorem angularFace_rays : (F.angularFace hz σ θ v hw).raySum = rayRow I.transported σ θ v S := by
  have H := F.slab_link (k.angularSizes hz).mem (k.angularSizes hz).sum F.normal.comparison
    k.large.numeric (k.angularSizes hz).threshold (k.angularSizes hz).small
      (k.angularSizes hz).broad (k.angularSizes hz).cap σ (F.labels.round σ θ) v
  have hO := H.opposite
  rw [rayRow,H.ray (fun _ hq => H.length_field (G := chiField I.transported σ θ) hO.slices_chi hq),
    H.ray (fun _ hq => H.length_field (G := defectField I.transported σ θ) hO.slices_defect hq),
    H.ray (fun _ hq => H.length_field (G := kappaBarField I.transported σ θ) hO.slices_kappaBar hq),
    H.ray (fun _ hq => H.length_field (G := zetaField I.transported σ θ) hO.slices_zeta hq),
    ← Optical.FixedFace.Charts.shear_eq]
  rfl

theorem angularFace_raySum : (F.angularFace hz σ θ v hw).raySum ≤
    ENNReal.ofReal (k.broad * z.second) := by
  rw [F.angularFace_rays hz σ θ v hw]
  exact (F.rays σ θ v).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans k.one_broad)))

/-- The directional cap bounds at the size `ℓ'`. -/
theorem angularFace_cap : (F.angularFace hz σ θ v hw).capNorm ⊤ .p +
    ((F.angularFace hz σ θ v hw).capNorm 2 .C + (F.angularFace hz σ θ v hw).capNorm 2 .Z) ≤
      ENNReal.ofReal (k.size * z.second) :=
  F.broad_cap F.normal.comparison (k.angularSizes hz) σ (F.labels.round σ θ) v hw

end FaceRecords

end Curvature.Strategy.Provisional
