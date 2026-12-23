import Curvature.Aggregation.PrefixOptics.Charts
import Curvature.Optical.Buffer.Angular.OrdinaryFields

/-!
# Strong norms of the ordinary fields on the graph faces

For Lemma `st:fd147-3:cut-heat`, step 2. The lengths of `χ, Bτ, d_Pτ, Lb, Bb, d_Pb` and of
`∇_B^P χ̂` on a face are those of the section fields whose norms `st:first-optical:fixed-ordinary`
bounds. Hence on `D₀` the sum of the norms `𝖲` of the first six in the graph labels and the norm of
the last in `L²(n dt dA_t)` are at most `C_o η`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072

universe u

namespace Curvature.Aggregation.PrefixHeat

open Angular (Space Sphere)
open Initial.Annulus (CutoffInput Parameters)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (OrdinaryLength ordinaryLength ordinaryLength_nonneg)
open Optical.Cylinder (domain)
open Optical.FixedFace.Projection
open Optical.NormalData (Event Sign minus)
open Sharp.Frame (SlabField)
open Strategy.Provisional

/-! ### Lengths on a face -/

section Opposite
variable {S Λ η K s : ℝ} {B : Lapse.Data S Λ η} {C : FixedFace.Charts B K}
    {P : SpherePhase B.product} {θ : Sphere} (hC : C.Opposite P θ) (v : ℝ) (hs : s ∈ Ioc 0 S)
    {z : Cylinder.Base} (hz : z ∈ domain s)
include hC hz

/-- The lengths of `χ`, `d_Pτ`, `d_Pb` and `∇_B^P χ̂` are those of the tensor fields on the face. -/
theorem opposite_tensors :
    ordinaryLength P θ .chi (C.faceIn v z) = (C.plane v hs).length (C.shear v) z ∧
    ordinaryLength P θ .dPtau (C.faceIn v z) =
      (C.plane v hs).length (C.sectionGradient v C.tau) z ∧
    ordinaryLength P θ .dPb (C.faceIn v z) =
      (C.plane v hs).length (C.sectionGradient v (FixedFace.b B C.U)) z ∧
    ordinaryLength P θ .BchiHat (C.faceIn v z) =
      (C.plane v hs).length (C.incomingField v) z := by
  have h₁ := hC.size_face v hs hz hC.slices_chi
  have s₂ := hC.slices_slope (f := fun q => PhaseSlab.tau P q θ) (g := C.tau)
    fun _ hq => hC.tau hq
  have s₃ := hC.slices_slope (f := fun q => P.b q θ) (g := FixedFace.b B C.U)
    fun _ hq => hC.b hq
  have h₂ := hC.size_face v hs hz s₂
  have h₃ := hC.size_face v hs hz s₃
  have h₄ := hC.size_face v hs hz hC.slices_incoming
  rw [← C.shear_eq v] at h₁
  exact ⟨h₁,h₂,h₃,h₄⟩

/-- The absolute values of `Bτ`, `Lb` and `Bb` are those of the functions on the face. -/
theorem opposite_scalars :
    ordinaryLength P θ .Btau (C.faceIn v z) =
      (C.plane v hs).length (C.onFace v C.incomingTrace) z ∧
    ordinaryLength P θ .Lb (C.faceIn v z) =
      (C.plane v hs).length ((C.plane v hs).DL (C.onFace v (FixedFace.b B C.U))) z ∧
    ordinaryLength P θ .Bb (C.faceIn v z) =
      (C.plane v hs).length (C.onFace v C.incomingLapse) z := by
  have hq := C.faceIn_maps v hs hz
  refine ⟨?_,?_,hC.size_incoming v hs hz⟩
  · rw [C.length_scalar v hs hz]
    change |diff B.times (fun q => PhaseSlab.tau P q θ) _ (P.B _ θ)| = _
    rw [FixedFace.Charts.Opposite.diff_on (fun q hq => hC.tau hq) hq,hC.Lbar hq]
    rfl
  · rw [C.DL_length v hs C.b_contDiff hz]
    change |diff B.times (fun q => P.b q θ) _ (P.L _ θ)| = _
    rw [FixedFace.Charts.Opposite.diff_on (fun q hq => hC.b hq) hq,hC.L hq]

end Opposite

/-! ### The norms in a transported chart -/

section Link
variable {S Λ d : ℝ} {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes} {I : Inputs P D hs S d z} {hc : Compared I.toFramed Λ} {a K : ℝ}
    {ha : a ∈ Icc (0:ℝ) 1} {hm : (1 + 2 * √2) * z.m ≤ a} {σ : Sign} {θ : Sphere}
    {C : FaceChart I.transported σ θ} {F : FixedFace.Charts (I.lapseData hc ha hm) K} {v : ℝ}
    (H : I.FaceLink hc ha hm C F v)
include H

local notation "𝓣" => I.transported
local notation "𝓗" => F.plane v I.full_interval

/-- The norm `𝖲` of a magnitude that is the length of a section field. -/
theorem link_maximum {f : Event → ℝ} {r : ℕ} {U : SlabField 0 r}
    (h : ∀ q ∈ domain S, f (F.faceIn v q) = (𝓗).length U q) : C.maxNorm v S f = (𝓗).S U := by
  have h₁ : C.maxNorm v S f =
      C.maxNorm v S (fieldLength 𝓣 σ θ fun p => Dispersive.Rays.scalar _ (f p)) := by
    refine congrArg (eLpNorm · 2 volume) (funext fun y => ?_)
    refine iSup_congr fun t => iSup_congr fun _ => congrArg ENNReal.ofReal ?_
    rw [fieldLength,size_scalar,abs_abs]
  rw [h₁]
  refine H.maximum fun q hq => ?_
  rw [fieldLength,size_scalar,h q hq]
  exact abs_of_nonneg ((𝓗).length_nonneg U _)

/-- The bulk norm of a magnitude that is the length of a section field. -/
theorem link_bulk {f : Event → ℝ} {r : ℕ} {U : SlabField 0 r}
    (h : ∀ q ∈ domain S, f (F.faceIn v q) = (𝓗).length U q) (q : ℝ≥0∞) :
    eLpNorm f q (faceMeasure 𝓣 σ θ v S) = (𝓗).bulk U q := by
  have h₁ : eLpNorm f q (faceMeasure 𝓣 σ θ v S) =
      bulkNorm 𝓣 σ θ v S q fun p => Dispersive.Rays.scalar _ (f p) := by
    rw [bulkNorm,← eLpNorm_norm]
    exact congrArg (eLpNorm · q _) (funext fun p => (size_scalar (f p)).symm)
  rw [h₁]
  refine H.bulk (fun q hq => ?_) q
  rw [fieldLength,size_scalar,h q hq]
  exact abs_of_nonneg ((𝓗).length_nonneg U _)

/-- The six strong norms and the incoming norm are terms of the ordinary energy of the face. -/
theorem link_rays :
    C.maxNorm v S (ordinaryLength ((𝓣).phase σ) θ .chi) +
        C.maxNorm v S (ordinaryLength ((𝓣).phase σ) θ .Btau) +
        C.maxNorm v S (ordinaryLength ((𝓣).phase σ) θ .dPtau) +
        C.maxNorm v S (ordinaryLength ((𝓣).phase σ) θ .Lb) +
        C.maxNorm v S (ordinaryLength ((𝓣).phase σ) θ .Bb) +
        C.maxNorm v S (ordinaryLength ((𝓣).phase σ) θ .dPb) ≤
          F.ordinaryEnergy v I.full_interval (𝓗).ν ∧
      eLpNorm (ordinaryLength ((𝓣).phase σ) θ .BchiHat) 2 (faceMeasure 𝓣 σ θ v S) ≤
        F.ordinaryEnergy v I.full_interval (𝓗).ν := by
  have hO := H.opposite
  have h₁ : C.maxNorm v S (ordinaryLength ((𝓣).phase σ) θ .chi) = (𝓗).S (F.shear v) :=
    link_maximum H fun q hq => (opposite_tensors hO v I.full_interval hq).1
  have h₂ : C.maxNorm v S (ordinaryLength ((𝓣).phase σ) θ .Btau) =
      (𝓗).S (F.onFace v F.incomingTrace) :=
    link_maximum H fun q hq => (opposite_scalars hO v I.full_interval hq).1
  have h₃ : C.maxNorm v S (ordinaryLength ((𝓣).phase σ) θ .dPtau) =
      (𝓗).S (F.sectionGradient v F.tau) :=
    link_maximum H fun q hq => (opposite_tensors hO v I.full_interval hq).2.1
  have h₄ : C.maxNorm v S (ordinaryLength ((𝓣).phase σ) θ .Lb) =
      (𝓗).S ((𝓗).DL (F.onFace v (FixedFace.b (I.lapseData hc ha hm) F.U))) :=
    link_maximum H fun q hq => (opposite_scalars hO v I.full_interval hq).2.1
  have h₅ : C.maxNorm v S (ordinaryLength ((𝓣).phase σ) θ .Bb) =
      (𝓗).S (F.onFace v F.incomingLapse) :=
    link_maximum H fun q hq => (opposite_scalars hO v I.full_interval hq).2.2
  have h₆ : C.maxNorm v S (ordinaryLength ((𝓣).phase σ) θ .dPb) =
      (𝓗).S (F.sectionGradient v (FixedFace.b (I.lapseData hc ha hm) F.U)) :=
    link_maximum H fun q hq => (opposite_tensors hO v I.full_interval hq).2.2.1
  have h₇ : eLpNorm (ordinaryLength ((𝓣).phase σ) θ .BchiHat) 2 (faceMeasure 𝓣 σ θ v S) =
      eLpNorm ((𝓗).length (F.incomingField v)) 2 (𝓗).ν :=
    link_bulk H (fun q hq => (opposite_tensors hO v I.full_interval hq).2.2.2) 2
  rw [h₁,h₂,h₃,h₄,h₅,h₆,h₇,FixedFace.Charts.ordinaryEnergy]
  constructor
  · refine le_trans ?_ (le_add_self.trans le_self_add)
    generalize (𝓗).S (F.shear v) = x₁
    generalize (𝓗).S (F.onFace v F.incomingTrace) = x₂
    generalize (𝓗).S (F.sectionGradient v F.tau) = x₃
    generalize (𝓗).S ((𝓗).DL (F.onFace v (FixedFace.b (I.lapseData hc ha hm) F.U))) = x₄
    generalize (𝓗).S (F.onFace v F.incomingLapse) = x₅
    generalize (𝓗).S (F.sectionGradient v (FixedFace.b (I.lapseData hc ha hm) F.U)) = x₆
    generalize (𝓗).S (F.torsion v) = y₁
    generalize (𝓗).S (F.onFace v F.mass) = y₂
    calc x₁ + x₂ + x₃ + x₄ + x₅ + x₆ ≤ (x₁ + x₂ + x₃ + x₄ + x₅ + x₆) + (y₁ + y₂) := le_self_add
      _ = x₁ + y₁ + x₃ + y₂ + x₂ + x₄ + x₅ + x₆ := by abel
  · exact (le_add_self.trans le_self_add).trans le_self_add

end Link

end Curvature.Aggregation.PrefixHeat
