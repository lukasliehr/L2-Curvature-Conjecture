import Curvature.Strategy.FaceRecords.FirstAngular
import Curvature.Strategy.PrefixAlignment.Main

/-!
# The angular hypotheses of prefix alignment from the face records

For the callers of Lemma `st:fd152-4:alignment`. The first angular bounds `st:fd152-4:angular` of
face records with `η` below their threshold give the hypotheses on `W = d_ωV[v]` and `p = d_ωb[v]`.
Lowering an index of `𝐃W` with the metric or with the observer metric gives arrays that differ only
by the signs of the entries with `T`, so that the two observer lengths agree.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Dispersive (Aligned)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.Alignment (Background FaceSetting)
open Optical.AngularGeometry (NormalSlab angular_direction two)
open Optical.NormalData (Event Sign)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- The observer length of `(X,Y) ↦ 𝐠(A₀X,Y)` is the one of `(X,Y) ↦ h(A₀X,Y)`. -/
theorem size_lowered {J : Time.Domain} (D : NormalSlab J Space Space) {q : ℝ × Space}
    (hq : q.1 ∈ J.carrier) (A₀ : (ℝ × Space) →L[ℝ] ℝ × Space) :
    PhaseSlab.size D q (two ((D.metric q).comp A₀)) = FixedFace.turnObserver D q A₀ := by
  obtain ⟨c,hc⟩ := PhaseSlab.exists_slice_frame D hq
  obtain ⟨b,h₀,h₁,hb⟩ := PhaseSlab.adapted_frame D hq hc
  have h (X : ℝ × Space) (j : Fin 4) :
      ‖D.metric q X (b j)‖ ^ 2 = ‖PhaseSlab.observer D q X (b j)‖ ^ 2 := by
    rw [PhaseSlab.metric_slice,PhaseSlab.observer_split D hq]
    refine Fin.cases ?_ (fun j => ?_) j
    · have h₂ : D.slice q X.2 (b 0).2 = 0 := by
        rw [h₀]
        exact map_zero _
      rw [h₂,add_zero,add_zero,neg_mul,neg_mul,norm_neg]
    · have h₂ : (b j.succ).1 = 0 := by rw [h₁]
      rw [h₂,mul_zero,mul_zero]
  refine (sq_eq_sq₀ (PhaseSlab.size_nonneg D _) (FixedFace.turnObserver_nonneg _)).mp ?_
  rw [FixedFace.turnObserver,PhaseSlab.size_sq D hq hb,PhaseSlab.size_sq D hq hb]
  exact Finset.sum_congr rfl fun I _ => h (A₀ (b (I 0))) (I 1)

section Congruence
variable {S : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {m m' : Event → ℝ}

theorem pointSup_eq_of (c : ℝ) (h : ∀ q : Event, q.1 ∈ Icc 0 S → |m q| = |m' q|) :
    pointSup T σ θ c S m = pointSup T σ θ c S m' :=
  iSup_congr fun q => iSup_congr fun hq => congrArg ENNReal.ofReal (h q hq.1)

theorem FaceChart.maxNorm_eq_of (C : FaceChart T σ θ) (c : ℝ)
    (h : ∀ q : Event, q.1 ∈ Icc 0 S → |m q| = |m' q|) : C.maxNorm c S m = C.maxNorm c S m' :=
  congrArg (fun f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ => eLpNorm f 2 volume) (funext fun y =>
    iSup_congr fun t => iSup_congr fun ht => congrArg ENNReal.ofReal (h (C.face c (t,y)) ht))

end Congruence

variable {S d : ℝ} {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes} {k : RecordConstants}

namespace FaceRecords
variable {I : Inputs P D hs S d z} (F : FaceRecords k I) (hz : z.η ≤ k.angularThreshold)
    (σ : Sign) (θ : Sphere) (v : ℝ) {w : planeAt θ} (hw : ‖w‖ = 1) {q : Event}
    (hq : q.1 ∈ Icc 0 S)
include hq

/-- The slice length of `W` of the background is the length of the record. -/
theorem turn_length : I.transported.slab.length q
    ((I.alignmentBackground F.normal.comparison).W σ θ w q) =
      (F.angularFace hz σ θ v hw).length .W q := by
  change _ = √((F.angularFace hz σ θ v hw).slab.product.metric q
    ((F.angularFace hz σ θ v hw).W q) ((F.angularFace hz σ θ v hw).W q))
  rw [F.angularFace_W hz σ θ v hw hq,PhaseSlab.metric_slice,mul_zero,zero_add]
  rfl

theorem turn_lapse : |(I.alignmentBackground F.normal.comparison).lapseRate σ θ w q| =
    |(F.angularFace hz σ θ v hw).length .p q| := by
  change _ = |(|(F.angularFace hz σ θ v hw).p q|)|
  rw [abs_abs,F.angularFace_p hz σ θ v hw hq]
  rfl

theorem turn_gradient : (I.alignmentBackground F.normal.comparison).lengthW σ θ w q =
    (F.angularFace hz σ θ v hw).length .observer q :=
  size_lowered I.transported.slab hq _

end FaceRecords

namespace FaceRecords
variable {I : Inputs P D hs S d z} (F : FaceRecords k I) (σ : Sign) (θ : Sphere) (w : planeAt θ)

/-- The slice length of `W` is continuous on the slab, caps included. -/
theorem turn_continuous : ContinuousOn (fun q => I.transported.slab.length q
    ((I.alignmentBackground F.normal.comparison).W σ θ w q)) (Lapse.slab S) := by
  have hW := (FixedFace.PhaseFields.W_smooth (B := F.lapseData) (I.transported.phase σ) θ
    (AngularGeometry.direction θ w)).continuousOn
  refine ((F.lapseData.metric_smooth.continuousOn.clm_apply hW).clm_apply hW).sqrt.congr
    fun q hq => ?_
  have h₁ : (I.transported.phase σ).W q θ (AngularGeometry.direction θ w) =
      (0,(I.alignmentBackground F.normal.comparison).W σ θ w q) :=
    (I.alignmentBackground F.normal.comparison).W_slab σ θ w hq.1
  refine congrArg Real.sqrt (Eq.symm ?_)
  change I.transported.slab.metric q ((I.transported.phase σ).W q θ (AngularGeometry.direction θ w))
    ((I.transported.phase σ).W q θ (AngularGeometry.direction θ w)) = _
  rw [h₁,PhaseSlab.metric_slice,mul_zero,zero_add]
  rfl

/-- The derivative `p` of the null lapse is continuous on the slab, caps included. -/
theorem lapseRate_continuous : ContinuousOn
    ((I.alignmentBackground F.normal.comparison).lapseRate σ θ w) (Lapse.slab S) := by
  refine (FixedFace.PhaseFields.bdot_smooth (B := F.lapseData) (I.transported.phase σ) θ
    (AngularGeometry.direction θ w)).continuousOn.congr fun q hq => ?_
  have hb : (I.transported.phase σ).b q = fun ν => I.transported.b σ q ν :=
    funext fun ν => I.transported.phase_b hq.1
  exact (congrArg (fun f => Dispersive.angularD f θ w) hb).symm.trans (angular_direction _ θ w).symm

/-- The angular hypotheses with the norms of `L^∞` for the bulk measure of the face. Both fields are
continuous on the closed face, so that these norms are the pointwise suprema. -/
theorem turnBounds_iff {C : ℝ} :
    I.TurnBounds F.normal.comparison F.labels.toLabelCharts C ↔
      (∀ (σ : Sign) (θ : Sphere) (c : ℝ) (v : planeAt θ), ‖v‖ = 1 →
        eLpNorm (fun q => I.transported.slab.length q
          ((I.alignmentBackground F.normal.comparison).W σ θ v q)) ⊤
            (faceMeasure I.transported σ θ c S) ≤ ENNReal.ofReal C) ∧
      ∀ (σ : Sign) (θ : Sphere) (c : ℝ) (v : planeAt θ), ‖v‖ = 1 →
        (F.labels.graphChart σ θ).maxNorm c S
            ((I.alignmentBackground F.normal.comparison).lengthW σ θ v) +
          eLpNorm ((I.alignmentBackground F.normal.comparison).lapseRate σ θ v) ⊤
            (faceMeasure I.transported σ θ c S) ≤ ENNReal.ofReal (C * z.η) := by
  have hs {σ : Sign} {θ : Sphere} {c : ℝ} : faceSet I.transported σ θ c S ⊆ Lapse.slab S :=
    fun q hq => ⟨hq.1,mem_univ _⟩
  have h₁ (σ θ c v) := (F.labels.graphChart σ θ).pointSup_top (c := c) I.length le_rfl
    ((F.turn_continuous σ θ v).mono hs)
  have h₂ (σ θ c v) := (F.labels.graphChart σ θ).pointSup_top (c := c) I.length le_rfl
    ((F.lapseRate_continuous σ θ v).mono hs)
  refine ⟨fun H => ⟨fun σ θ c v hv => (h₁ σ θ c v).symm.trans_le (H.normal σ θ c v hv),
    fun σ θ c v hv => ?_⟩,fun H => ⟨fun σ θ c v hv => (h₁ σ θ c v).trans_le (H.1 σ θ c v hv),
      fun σ θ c v hv => ?_⟩⟩
  · rw [← h₂]
    exact H.turn σ θ c v hv
  · rw [h₂]
    exact H.2 σ θ c v hv

end FaceRecords

/-- The first angular bounds give the angular hypotheses of prefix alignment with a constant that
depends on the constants of the records only. -/
theorem exists_turnBounds (k : RecordConstants) : ∃ CA : ℝ, 1 ≤ CA ∧
    ∀ {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
      {p : Parameters A} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
      {S d : ℝ} {z : Sizes} {I : Inputs P D hs S d z} (F : FaceRecords k I),
      z.η ≤ k.angularThreshold →
        I.TurnBounds F.normal.comparison F.labels.toLabelCharts CA := by
  obtain ⟨-,CA,hA,H⟩ := first_angular k
  refine ⟨CA,hA,fun {_ _ _ _ _ _ _ _ _ I} F hz => ⟨fun σ θ v w hw => ?_,fun σ θ v w hw => ?_⟩⟩
  · obtain ⟨-,-,-,h,-⟩ := H F hz σ θ v hw
    refine le_trans (le_of_eq (pointSup_eq_of v fun q hq => ?_)) h
    exact congrArg abs (F.turn_length hz σ θ v hw hq)
  · obtain ⟨-,-,-,-,h⟩ := H F hz σ θ v hw
    refine le_trans (le_of_eq (congrArg₂ (· + ·) ((F.labels.graphChart σ θ).maxNorm_eq_of v
      fun q hq => ?_) (pointSup_eq_of v fun q hq => ?_))) h
    · exact congrArg abs (F.turn_gradient hz σ θ v hw hq)
    · exact F.turn_lapse hz σ θ v hw hq

/-- The conclusions of `st:fd152-4:alignment` for all face records below one threshold with the
sharp bounds. The angular hypotheses hold by `st:fd152-4:angular`, so that the constants depend on
the constants of the records and on `K_f, C_s` and the common choices only. -/
theorem record_alignment {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} (P : Choices p) (k : RecordConstants) {Kf Cs : ℝ} (hf : 1 ≤ Kf)
    (hs : 1 ≤ Cs) : ∃ K C a : ℝ, 1 ≤ K ∧ 1 ≤ C ∧ 0 < a ∧ a ≤ ((4800*C)^2)⁻¹ ∧
    ∀ {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S d : ℝ} {z : Sizes}
      {I : Inputs P D hs S d z} (F : FaceRecords k I)
      (Q : F.labels.toPrefixLabels.PlanarSettings Kf), z.η ≤ a → SharpBounds Q k.profiles Cs z.η →
      Background.Outputs (B := I.alignmentBackground F.normal.comparison)
        (L := F.labels.toLabelCharts) (fun σ θ c => FaceSetting.ofPlanar (Q σ θ c))
          k.profiles K C z.η ∧
      ∀ σ : Sign, ∀ J ⊆ Icc 0 S, J.OrdConnected →
        ((I.phases.strichartz σ).family (PhasePair.time_slab I.toFramed)).Hypotheses J (1/800) ∧
          Aligned ((I.phases.strichartz σ).family (PhasePair.time_slab I.toFramed)) J (1/2400) := by
  obtain ⟨CA,hA,h⟩ := exists_turnBounds k
  obtain ⟨K,C,a,hK,hC,ha,haC,H⟩ := prefix_alignment P k hf hs hA
  exact ⟨K,C,min a k.angularThreshold,hK,hC,lt_min ha k.angularThreshold_pos,
    (min_le_left _ _).trans haC,fun F Q hz hq =>
      H F Q (hz.trans (min_le_left _ _)) hq (h F (hz.trans (min_le_right _ _)))⟩

end Curvature.Strategy.Provisional
