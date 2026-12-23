import Curvature.Optical.FixedFace.Broad.PlaneNorms
import Curvature.Strategy.Provisional.Ordinary.FaceLinks
import Curvature.Strategy.Provisional.Ordinary.Flux
import Curvature.Strategy.Provisional.Ordinary.LapseFamily
import Curvature.Strategy.Provisional.Ordinary.OrdinaryBounds

/-!
# The norms of a full face in fixed-face charts

For `st:fd152-2:ordinary`. The bulk, cap and ray norms of a face are intrinsic. In the fixed-face
charts of any transported chart they are the norms of the plane energy, for the measure
`n dt dA_t`. The mixed norms of the chart are the mixed norms of the plane energy. This identifies
the three broad rows, the flux row, the seven energies and the five maxima.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.AngularGeometry
open Optical.Cylinder (domain)
open Optical.FixedFace (screen_tensor)
open Optical.Lapse (slab)
open Optical.NormalData (Event Sign)
open Sharp.Frame (SlabField)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-- Norms under a map which is continuous and injective on a set that carries the measure. The
function need not be measurable. -/
theorem eLpNorm_map_injOn {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {A : Set X} (hA : MeasurableSet A) (hμ : ∀ᵐ x ∂μ, x ∈ A) {φ : X → Y}
    (hφ : ContinuousOn φ A) (hi : InjOn φ A) (m : Y → ℝ) (q : ℝ≥0∞) :
    eLpNorm m q (μ.map φ) = eLpNorm (fun x => m (φ x)) q μ := by
  have he := hφ.measurableEmbedding hA hi
  have hs := MeasurableEmbedding.subtype_coe hA
  have hr := Measure.restrict_eq_self_of_ae_mem hμ
  have hc : (μ.comap (Subtype.val : A → X)).map Subtype.val = μ :=
    (map_comap_subtype_coe hA μ).trans hr
  have hm : AEMeasurable φ ((μ.comap (Subtype.val : A → X)).map Subtype.val) := by
    rw [hc,← hr]
    exact hφ.aemeasurable hA
  have h₁ : μ.map φ = (μ.comap (Subtype.val : A → X)).map (A.restrict φ) := by
    conv_lhs => rw [← hc]
    exact AEMeasurable.map_map_of_aemeasurable hm hs.measurable.aemeasurable
  rw [h₁,he.eLpNorm_map_measure]
  conv_rhs => rw [← hc,hs.eLpNorm_map_measure]
  rfl

variable {S Λ d : ℝ} {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes}

/-- Fixed-face charts of the lapse data of the inputs with the face map and the area density of a
transported chart, at the level v. -/
structure Inputs.FaceLink (I : Inputs P D hs S d z) (hc : Compared I.toFramed Λ) {a K : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hm : (1 + 2 * √2) * z.m ≤ a) {σ : Sign} {θ : Sphere}
    (C : FaceChart I.transported σ θ) (F : FixedFace.Charts (I.lapseData hc ha hm) K)
    (v : ℝ) : Prop where
  opposite : F.Opposite (I.transported.phase σ) θ
  point : ∀ q, F.faceIn v q = C.face v q
  density : ∀ q ∈ domain S, (F.plane v I.full_interval).J q = C.density (q.1,(v,q.2))

/-- The charts constructed from the transported chart satisfy the link. -/
theorem Inputs.fixedCharts_link (I : Inputs P D hs S d z) (hc : Compared I.toFramed Λ) {a : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hm : (1 + 2 * √2) * z.m ≤ a) {σ : Sign} {θ : Sphere}
    (ht : a ≤ Lapse.provisionalThreshold Λ) (C : FaceChart I.transported σ θ)
    (Φ : ℝ → FaceLabels ≃ₘ[ℝ] Space) (hΦ : ∀ q, C.X q = Φ q.1 q.2) {K₀ K : ℝ}
    (hC : C.Comparison K₀) (h1 : 1 ≤ K₀) (hK : K₀ ≤ K) (v : ℝ) :
    I.FaceLink hc ha hm C (I.fixedCharts hc ha hm ht C Φ hΦ hC h1 hK) v where
  opposite := I.fixedCharts_opposite hc ha hm ht C Φ hΦ hC h1 hK
  point q := Prod.ext rfl (hΦ (q.1,(v,q.2))).symm
  density q hq := I.fixedCharts_density hc ha hm ht C Φ hΦ hC h1 hK v I.full_interval hq.1 q.2

namespace Inputs.FaceLink

variable {I : Inputs P D hs S d z} {hc : Compared I.toFramed Λ} {a K : ℝ}
    {ha : a ∈ Icc (0:ℝ) 1} {hm : (1 + 2 * √2) * z.m ≤ a} {σ : Sign} {θ : Sphere}
    {C : FaceChart I.transported σ θ} {F : FixedFace.Charts (I.lapseData hc ha hm) K} {v : ℝ}
    (H : I.FaceLink hc ha hm C F v)
include H

local notation "𝓗" => F.plane v I.full_interval
local notation "𝓣" => I.transported
local notation "φ₀" => I.transported.phase σ

omit H in
theorem full_ae (F : FixedFace.Charts (I.lapseData hc ha hm) K) (v : ℝ) :
    ∀ᵐ q ∂(F.plane v I.full_interval).ν, q ∈ domain S :=
  (withDensity_absolutelyContinuous _ _).ae_le (F.domain_ae v I.full_interval)

/-- The measure `n√det γ dt dy` of the chart is the measure of the plane energy. -/
theorem measure : (FaceChart.stripMeasure S).withDensity
    (fun q => ENNReal.ofReal (C.bulkDensity v q)) = (𝓗).ν := by
  rw [← (𝓗).weighted_eq]
  refine withDensity_congr_ae ?_
  have h : ∀ᵐ q ∂FaceChart.stripMeasure S, q ∈ (Icc 0 S ×ˢ univ : Set (ℝ × R₂)) := by
    rw [FaceChart.stripMeasure_eq]
    exact ae_restrict_mem (measurableSet_Icc.prod .univ)
  filter_upwards [h] with q hq
  refine congrArg ENNReal.ofReal ?_
  change I.transported.slab.n (C.face v q) * C.density (q.1,(v,q.2)) =
    (𝓗).J q * (I.lapseData hc ha hm).n (F.faceIn v q)
  rw [H.density q hq,H.point q,mul_comm]
  rfl

omit H in
theorem face_injOn (C : FaceChart I.transported σ θ) (v : ℝ) :
    InjOn (C.face v) (Icc 0 S ×ˢ univ) := by
  rintro ⟨t,y⟩ hq ⟨t',y'⟩ - he
  have h₁ : t = t' := congrArg Prod.fst he
  subst h₁
  have h₂ : C.X (t,(v,y)) = C.X (t,(v,y')) := congrArg Prod.snd he
  have h₃ := congrArg (fun x => C.inverse (t,x)) h₂
  have h₄ := (C.slices.right t hq.1 (v,y)).symm.trans (h₃.trans (C.slices.right t hq.1 (v,y')))
  have h₅ : y = y' := congrArg Prod.snd h₄
  rw [h₅]

variable {k r : ℕ} {G : SlotField k} {U : SlabField 0 r}

/-- The bulk norms of a field whose length on the face is the function g. -/
theorem bulk_function {g : Cylinder.Base → ℝ}
    (h : ∀ q ∈ domain S, fieldLength 𝓣 σ θ G (F.faceIn v q) = g q) (q : ℝ≥0∞) :
    bulkNorm 𝓣 σ θ v S q G = eLpNorm g q (𝓗).ν := by
  have hA : MeasurableSet (Icc 0 S ×ˢ univ : Set (ℝ × R₂)) := measurableSet_Icc.prod .univ
  have hb := full_ae F v
  rw [← H.measure] at hb
  rw [bulkNorm,C.faceMeasure_map le_rfl v,
    eLpNorm_map_injOn hA hb (C.face_continuousOn v) (face_injOn C v),H.measure]
  refine eLpNorm_congr_ae ?_
  filter_upwards [full_ae F v] with q hq
  rw [← H.point q]
  exact h q hq

/-- The bulk norms of a field and of its restriction to the face. -/
theorem bulk (h : ∀ q ∈ domain S, fieldLength 𝓣 σ θ G (F.faceIn v q) = (𝓗).length U q)
    (q : ℝ≥0∞) : bulkNorm 𝓣 σ θ v S q G = (𝓗).bulk U q := H.bulk_function h q

/-- The cap norms of a field and of its restriction to the face. -/
theorem cap (h : ∀ q ∈ domain S, fieldLength 𝓣 σ θ G (F.faceIn v q) = (𝓗).length U q)
    (q : ℝ≥0∞) : capNorm 𝓣 σ θ v q G = (𝓗).cap U q := by
  have h0 := zero_time I.transported
  have hX : Continuous fun y : R₂ => C.X (0,(v,y)) :=
    ((C.smooth.spatial h0).continuous).comp (by fun_prop)
  have hi : Function.Injective fun y : R₂ => C.X (0,(v,y)) := fun y y' he => by
    have h₃ := congrArg (fun x => C.inverse (0,x)) he
    exact congrArg Prod.snd
      ((C.slices.right 0 h0 (v,y)).symm.trans (h₃.trans (C.slices.right 0 h0 (v,y'))))
  have hd : (fun y : R₂ => ENNReal.ofReal (C.density (0,(v,y)))) =
      fun y => ENNReal.ofReal (((𝓗).P 0).ρ y) :=
    funext fun y => congrArg ENNReal.ofReal (H.density (0,y) ⟨h0,mem_univ _⟩).symm
  have h₁ : eLpNorm (fun x => fieldLength 𝓣 σ θ G (0,x)) q (faceArea 𝓣 σ θ v 0) =
      eLpNorm (fun y : R₂ => fieldLength 𝓣 σ θ G (0,C.X (0,(v,y)))) q
        (volume.withDensity fun y : R₂ => ENNReal.ofReal (((𝓗).P 0).ρ y)) := by
    rw [C.section_area h0 v,hd]
    exact eLpNorm_map_injOn .univ (ae_of_all _ mem_univ) hX.continuousOn hi.injOn _ q
  have h₂ : (fun y : R₂ => fieldLength 𝓣 σ θ G (0,C.X (0,(v,y)))) =
      fun y => (𝓗).length U (0,y) := funext fun y =>
    (congrArg (fieldLength 𝓣 σ θ G) (H.point (0,y)).symm).trans (h (0,y) ⟨h0,mem_univ _⟩)
  rw [h₂] at h₁
  exact h₁

/-- The ray norms of a field and of its restriction to the face. -/
theorem ray (h : ∀ q ∈ domain S, fieldLength 𝓣 σ θ G (F.faceIn v q) = (𝓗).length U q) :
    rayNorm 𝓣 σ θ v S G = (𝓗).Q U := by
  rw [C.rayNorm_eq (I.uniformDatum hc) v le_rfl]
  refine iSup_congr fun y => eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht'
  have hp := H.point (t,y)
  refine Eq.trans ?_ (h (t,y) ⟨ht',mem_univ _⟩)
  rw [hp]
  rfl

/-- The mixed norm of a field in the chart is the mixed norm of its restriction. -/
theorem maximum (h : ∀ q ∈ domain S, fieldLength 𝓣 σ θ G (F.faceIn v q) = (𝓗).length U q) :
    C.maxNorm v S (fieldLength 𝓣 σ θ G) = (𝓗).S U := by
  rw [PlaneEnergy.S_eq,FaceChart.maxNorm]
  refine congrArg (eLpNorm · 2 volume) (funext fun y => ?_)
  refine iSup_congr fun t => iSup_congr fun ht' => congrArg ENNReal.ofReal ?_
  rw [← H.point (t,y),h (t,y) ⟨ht',mem_univ _⟩]
  exact abs_of_nonneg ((𝓗).length_nonneg U _)

section Energy
variable {R : Bel.ChartPoint → Bel.ChartSpace [×k]→L[ℝ] ℝ} (h : F.Slices G R)
include h

theorem length_field {q : Cylinder.Base} (hq : q ∈ domain S) :
    fieldLength 𝓣 σ θ G (F.faceIn v q) = (𝓗).length (F.faceField v R) q :=
  H.opposite.size_face v I.full_interval hq h

variable (hG : PositivePhase.ScreenTensor (I.transported.phase σ) θ G)
    (hR : ContDiffOn ℝ ∞ R (slab S))
include hG hR

theorem length_nabla {q : Cylinder.Base} (hq : q ∈ domain S) :
    fieldLength 𝓣 σ θ (Dispersive.Rays.nablaP φ₀ θ G) (F.faceIn v q) =
      (𝓗).length ((𝓗).gradient (F.faceField v R)) q := by
  have h₁ := H.opposite.size_nabla v I.full_interval hq hG hR h
  have h₂ := nablaP_eq (T := 𝓣) (σ := σ) (θ := θ) (p := F.faceIn v q) G
  rw [← h₁,fieldLength,h₂]
  rfl

theorem length_transport {q : Cylinder.Base} (hq : q ∈ domain S) :
    fieldLength 𝓣 σ θ (Dispersive.Rays.nablaL φ₀ θ G) (F.faceIn v q) =
      (𝓗).length ((𝓗).DL (F.faceField v R)) q := by
  have h₁ := H.opposite.size_DL v I.full_interval hq hG hR h
  have h₂ : Dispersive.Rays.nablaL φ₀ θ G (F.faceIn v q) =
      (φ₀).DP θ G (F.faceIn v q) ((φ₀).L (F.faceIn v q) θ) := rfl
  rw [← h₁,fieldLength,h₂]
  rfl

/-- The energy of a smooth screen tensor over the face is the energy of its restriction. -/
theorem energy : faceEnergy 𝓣 σ θ v S G = (𝓗).E (F.faceField v R) := by
  have e₀ := H.bulk (fun _ hq => H.length_field h hq) 2
  have e₁ := H.bulk (fun _ hq => H.length_nabla h hG hR hq) 2
  have e₂ := H.bulk (fun _ hq => H.length_transport h hG hR hq) 2
  have c₂ := H.cap (fun _ hq => H.length_field h hq) 2
  have c₄ := H.cap (fun _ hq => H.length_field h hq) 4
  rw [PlaneEnergy.E_eq,← e₀,← e₁,← e₂,← c₂,← c₄]
  rfl

end Energy

end Inputs.FaceLink

end Curvature.Strategy.Provisional
