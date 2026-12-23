import Curvature.Aggregation.PrefixData.FaceSix
import Curvature.Strategy.Provisional.Frame.Energies
import Curvature.Strategy.Provisional.Frame.Fields

/-!
# The plane energy of a graph face

For `st:fd147-3:magnitudes`. The face `{v_σ = c}` in the graph labels is a transported plane whose
section metrics have the comparison of the graph chart alone. A screen field on the slab gives a
smooth tensor on this plane with the projected derivatives, its bulk measure is `n dt dA_t`, and its
sections carry `dA_t`. So the first energy of the plane is the energy of the face, and the norms of
the preceding file hold on the face with a constant for the comparison of the graph metric.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum nablaL nablaP)
open Optical
open Optical.NormalData (Event Sign)
open Sharp.Frame (SlabField)
open Strategy.Provisional

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

section Chart
variable {s Λ : ℝ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A global transported chart with lapse in `[1/2,1]` as a transported plane. -/
def chartPlane (H : BroadFace.Chart s Λ E M)
    (hn : ∀ z ∈ ClosedData.cylinder 0 s R₂, H.n z ∈ Icc (1/2:ℝ) 1) : PlaneEnergy Λ s where
  time := H.time
  P := H.P
  metric := H.γ_smooth.congr fun z hz => H.P_g hz.1 z.2
  n := H.n
  smooth := H.n_smooth
  lapse := hn
  A := H.A
  connection := H.A_smooth
  compatible t ht x v w := by
    have hz : (t,x) ∈ ClosedData.cylinder 0 s R₂ := ClosedData.mem ht
    refine (H.metric_derivative hz v w).congr_deriv ?_
    rw [(H.P t).symm x v,H.A_apply hz,H.A_apply hz,H.transport.K_symm (H.on_face hz) w v,two_mul]

end Chart

variable {S Λ D : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}

local notation "𝓧" => ClosedData.cylinder 0 S R₂

section Face
variable (L : PrefixLabels h o) (H : L.Comparison D) (σ : Sign) (θ : Sphere) (c : ℝ) {K : ℝ}
  (hG : (L.graphChart σ θ).Comparison K) (hK : 2 ≤ K)

/-- The graph face of level c as a global transported chart, for a constant which dominates the
comparison of the graph metric and two. The other comparisons of the labels do not enter. -/
def graphFaceChart : BroadFace.Chart S K Space Space where
  time := ⟨T.pos,T.le_one⟩
  one_le := one_le_two.trans hK
  d := (L.branch H σ θ).d
  full := (L.branch H σ θ).full
  o := (L.branch H σ θ).o
  u := c
  x := (L.branch H σ θ).face c
  transport := (L.branch H σ θ).transport c
  whole := (L.branch H σ θ).whole c
  inverse := (L.branch H σ θ).inverse c
  comparison z hz v := by
    have h₁ := hG z.1 hz.1 (c,z.2) (0,v)
    simp only [zero_pow (by decide : 2 ≠ (0:ℕ)),zero_add] at h₁
    have h₂ : ((L.branch H σ θ).transport c).γ z v v =
        (L.graphChart σ θ).metric (z.1,(c,z.2)) (0,v) (0,v) := L.branch_metric H σ θ c hz v v
    rw [h₂]
    exact h₁
  lapse z hz := by
    have h₁ := (L.branch H σ θ).lapse (z.1,(L.branch H σ θ).face c z) (ClosedData.mem hz.1)
    have h₂ := inv_anti₀ (by norm_num : (0:ℝ) < 2) hK
    rw [← one_div (2:ℝ)] at h₂
    exact ⟨h₂.trans h₁.1,h₁.2.trans (one_le_two.trans hK)⟩

/-- The graph face of level c as a transported plane. -/
def graphPlane : PlaneEnergy K S :=
  chartPlane (graphFaceChart L H σ θ c hG hK) fun z hz =>
    h.lapse z.1 hz.1 ((L.graphChart σ θ).X (z.1,(c,z.2)))

theorem graphPlane_lapse (z : ℝ × R₂) : (graphPlane L H σ θ c hG hK).n z =
    T.slab.n ((L.graphChart σ θ).face c z) := rfl

/-- The area density of the plane is the density of the graph chart. -/
theorem graphPlane_density {z : ℝ × R₂} (hz : z ∈ 𝓧) :
    ((graphPlane L H σ θ c hG hK).P z.1).ρ z.2 = (L.graphChart σ θ).density (z.1,(c,z.2)) := by
  have h₁ : ((graphPlane L H σ θ c hG hK).P z.1).matrix z.2 =
      (L.graphChart σ θ).sectionMatrix (z.1,(c,z.2)) := by
    refine Matrix.ext fun i j => ?_
    refine (congrArg (fun g : R₂ →L[ℝ] R₂ →L[ℝ] ℝ => g (Sobolev.axis i) (Sobolev.axis j))
      ((graphFaceChart L H σ θ c hG hK).P_g hz.1 z.2)).trans ?_
    refine (L.branch_metric H σ θ c hz _ _).trans ?_
    simp [FaceChart.sectionMatrix,Buffer.gram,Sobolev.axis]
  rw [Heat.Plane.Comparable.ρ,h₁]
  rfl

/-- The section of the plane at time t carries the area of the section of the face. -/
theorem graphPlane_section {t : ℝ} (ht : t ∈ Icc 0 S) (m : Event → ℝ) (q : ℝ≥0∞) :
    eLpNorm (fun y => m ((L.graphChart σ θ).face c (t,y))) q
      ((graphPlane L H σ θ c hG hK).area t) =
        eLpNorm (fun x => m (t,x)) q (faceArea T σ θ c t) := by
  refine Eq.trans ?_ ((L.graphChart σ θ).eLpNorm_faceArea c ht (fun x => m (t,x)) q).symm
  have h₁ : (graphPlane L H σ θ c hG hK).area t = volume.withDensity fun y : R₂ =>
      ENNReal.ofReal ((L.graphChart σ θ).density (t,(c,y))) :=
    congrArg (volume.withDensity ·) (funext fun y => congrArg ENNReal.ofReal
      (graphPlane_density L H σ θ c hG hK (z := (t,y)) ⟨ht,mem_univ _⟩))
  rw [h₁]
  rfl

/-- The bulk measure of the plane is the measure `n dt dA_t` of the face in the labels. -/
theorem graphPlane_bulk (m : Event → ℝ) (q : ℝ≥0∞) :
    eLpNorm (fun z => m ((L.graphChart σ θ).face c z)) q (graphPlane L H σ θ c hG hK).ν =
      eLpNorm m q (faceMeasure T σ θ c S) := by
  rw [(L.graphChart σ θ).eLpNorm_faceMeasure c m q]
  refine congrArg (fun μ => eLpNorm (fun z => m ((L.graphChart σ θ).face c z)) q μ) ?_
  have hm : MeasurableSet (Icc 0 S ×ˢ (univ : Set R₂)) := measurableSet_Icc.prod .univ
  have hd : ContinuousOn (fun z : ℝ × R₂ => (L.graphChart σ θ).density (z.1,(c,z.2)))
      (Icc 0 S ×ˢ univ) := (L.graphChart σ θ).density_smooth.smooth.continuousOn.comp
    (FaceChart.label_continuous c).continuousOn fun _ hp => ⟨hp.1,mem_univ _⟩
  have hn : ContinuousOn (fun z : ℝ × R₂ => T.slab.n ((L.graphChart σ θ).face c z))
      (Icc 0 S ×ˢ univ) := (graphPlane L H σ θ c hG hK).smooth.continuousOn
  have h₁ : Sharp.Frame.slabMeasure S (graphPlane L H σ θ c hG hK).P =
      (FaceChart.stripMeasure S).withDensity fun z : ℝ × R₂ =>
        ENNReal.ofReal ((L.graphChart σ θ).density (z.1,(c,z.2))) :=
    withDensity_congr_ae ((strip_ae S).mono fun z hz =>
      congrArg ENNReal.ofReal (graphPlane_density L H σ θ c hG hK hz))
  change (Sharp.Frame.slabMeasure S (graphPlane L H σ θ c hG hK).P).withDensity
    (fun z => ENNReal.ofReal (T.slab.n ((L.graphChart σ θ).face c z))) = _
  rw [h₁]
  have a₁ : AEMeasurable (fun z : ℝ × R₂ =>
      ENNReal.ofReal ((L.graphChart σ θ).density (z.1,(c,z.2)))) (FaceChart.stripMeasure S) := by
    rw [FaceChart.stripMeasure_eq]
    exact (hd.aemeasurable hm).ennreal_ofReal
  have a₂ : AEMeasurable (fun z : ℝ × R₂ =>
      ENNReal.ofReal (T.slab.n ((L.graphChart σ θ).face c z))) (FaceChart.stripMeasure S) := by
    rw [FaceChart.stripMeasure_eq]
    exact (hn.aemeasurable hm).ennreal_ofReal
  rw [← withDensity_mul₀ a₁ a₂]
  refine withDensity_congr_ae ((strip_ae S).mono fun z hz => ?_)
  have h₂ := h.lapse z.1 hz.1 ((L.graphChart σ θ).X (z.1,(c,z.2)))
  have h₃ : 0 ≤ T.slab.n ((L.graphChart σ θ).face c z) :=
    (by norm_num : (0:ℝ) ≤ 1/2).trans h₂.1
  exact (mul_comm _ _).trans (ENNReal.ofReal_mul h₃).symm

/-! ### Screen fields -/

variable {k : ℕ}

theorem graphPlane_length (F : SlotField k) {z : ℝ × R₂} (hz : z ∈ 𝓧) :
    (graphPlane L H σ θ c hG hK).length ((L.graphChart σ θ).planeField c F) z =
      fieldLength T σ θ F ((L.graphChart σ θ).face c z) :=
  L.length_chart H σ θ c (graphFaceChart L H σ θ c hG hK) (fun _ _ => rfl) F hz

theorem graphPlane_bulk_field (F : SlotField k) (q : ℝ≥0∞) :
    (graphPlane L H σ θ c hG hK).bulk ((L.graphChart σ θ).planeField c F) q =
      bulkNorm T σ θ c S q F := by
  refine Eq.trans (eLpNorm_congr_ae ?_)
    (graphPlane_bulk L H σ θ c hG hK (fieldLength T σ θ F) q)
  have hs : ∀ᵐ z ∂(graphPlane L H σ θ c hG hK).ν, z ∈ 𝓧 :=
    ((withDensity_absolutelyContinuous _ _).trans
      (withDensity_absolutelyContinuous _ _)).ae_le (strip_ae S)
  exact hs.mono fun z hz => graphPlane_length L H σ θ c hG hK F hz

theorem graphPlane_section_field (F : SlotField k) {t : ℝ} (ht : t ∈ Icc 0 S) (q : ℝ≥0∞) :
    eLpNorm (fun y => (graphPlane L H σ θ c hG hK).length ((L.graphChart σ θ).planeField c F) (t,y))
      q ((graphPlane L H σ θ c hG hK).area t) =
        eLpNorm (fun x => fieldLength T σ θ F (t,x)) q (faceArea T σ θ c t) :=
  Eq.trans (congrArg (fun f : R₂ → ℝ => eLpNorm f q _) (funext fun y =>
      graphPlane_length L H σ θ c hG hK F (z := (t,y)) ⟨ht,mem_univ _⟩))
    (graphPlane_section L H σ θ c hG hK ht (fieldLength T σ θ F) q)

variable {F : SlotField k} (hF : (T.phase σ).ScreenTensor θ F)
include hF

/-- The first energy of a screen field on the plane is its energy on the face. -/
theorem graphPlane_energy : (graphPlane L H σ θ c hG hK).E ((L.graphChart σ θ).planeField c F) =
    faceEnergy T σ θ c S F := by
  have hs : ∀ᵐ z ∂(graphPlane L H σ θ c hG hK).ν, z ∈ 𝓧 :=
    ((withDensity_absolutelyContinuous _ _).trans
      (withDensity_absolutelyContinuous _ _)).ae_le (strip_ae S)
  have h₁ : (graphPlane L H σ θ c hG hK).bulk ((graphPlane L H σ θ c hG hK).gradient
      ((L.graphChart σ θ).planeField c F)) 2 =
        bulkNorm T σ θ c S 2 (nablaP (T.phase σ) θ F) := by
    refine Eq.trans (eLpNorm_congr_ae (hs.mono fun z hz => ?_))
      (graphPlane_bulk_field L H σ θ c hG hK (nablaP (T.phase σ) θ F) 2)
    exact congrArg (Tensor.metricNorm ((graphPlane L H σ θ c hG hK).flat z))
      (L.gradient_chart H σ θ c (graphFaceChart L H σ θ c hG hK) (fun _ _ => rfl) hF hz)
  have h₂ : (graphPlane L H σ θ c hG hK).bulk ((graphPlane L H σ θ c hG hK).DL
      ((L.graphChart σ θ).planeField c F)) 2 =
        bulkNorm T σ θ c S 2 (nablaL (T.phase σ) θ F) := by
    refine Eq.trans (eLpNorm_congr_ae (hs.mono fun z hz => ?_))
      (graphPlane_bulk_field L H σ θ c hG hK (nablaL (T.phase σ) θ F) 2)
    refine congrArg (Tensor.metricNorm ((graphPlane L H σ θ c hG hK).flat z)) ?_
    have hn : 0 < T.slab.n ((L.graphChart σ θ).face c z) := lt_of_lt_of_le (by norm_num)
      (h.lapse z.1 hz.1 ((L.graphChart σ θ).X (z.1,(c,z.2)))).1
    have ht : (graphPlane L H σ θ c hG hK).Dt ((L.graphChart σ θ).planeField c F) z =
        T.slab.n ((L.graphChart σ θ).face c z) •
          (L.graphChart σ θ).planeField c (nablaL (T.phase σ) θ F) z :=
      L.time_setting H σ θ c hF hz
    rw [PlaneEnergy.DL,ht,graphPlane_lapse,smul_smul,inv_mul_cancel₀ hn.ne',one_smul]
  have h₃ (q : ℝ≥0∞) : (graphPlane L H σ θ c hG hK).cap ((L.graphChart σ θ).planeField c F) q =
      capNorm T σ θ c q F :=
    graphPlane_section_field L H σ θ c hG hK F ⟨le_rfl,T.pos.le⟩ q
  change (graphPlane L H σ θ c hG hK).bulk _ 2 + (graphPlane L H σ θ c hG hK).bulk _ 2 +
    (graphPlane L H σ θ c hG hK).bulk _ 2 + _ + _ = _
  rw [h₁,h₂,h₃,h₃,graphPlane_bulk_field]
  rfl

end Face

end Curvature.Aggregation.PrefixData
