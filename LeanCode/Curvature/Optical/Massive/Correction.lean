import Curvature.Optical.Massive.Correction.Apply
import Curvature.Optical.Massive.FaceTraces
import Curvature.Optical.Massive.Slice

/-!
# The corrected time term for either massive block

Proposition `st:a16-massive:correction`. Choose thresholds and bounds
before the face and the input energy. The ordinary differentiated
inverse comes from the bulk Fourier estimate. Its realization may
use a different graph comparison constant from the corrected
inverse on the face.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Correction

open Sharp (X time slab Cutoff)
open Sobolev (L2Class Hs Gradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Fourier.ProductL2 (slice slice_of_ae)
open Besov (Bulk mem_admissible)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000
open scoped Manifold
open FaceTraces (Encoding G H V System Estimates CovectorData)
open Graph (Models)
open Differentiation (inputDerivative inputDerivative_ae)
open EnergySpace (clock)
open EnergyProduct (restrict)

universe u v
variable {E : Type u} {Y : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
    {s C₀ h η m C b A L K : ℝ} {χ : Cutoff}
    {W Z : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] {ι : Type} [Fintype ι] {p q : ι → ℕ}
    {D : Block W} (J : Encoding W p q) {I : W →ₗᵢ[ℝ] Z}
    {f : ℝ × X → Ambient p q} {R : Bulk s W →L[ℂ] Bulk s (G W)}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1400000

def OnFaces (χ : Cutoff) (C₀ c A K L : ℝ) (D : Block W)
    (J : Encoding W p q) (I : W →ₗᵢ[ℝ] Z) : Prop :=
  ∀ {E : Type u} {Y : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
    {h η s : ℝ} (F : Face C₀ h η s E Y) (hs : h + η ≤ c) (hle : c ≤ (2*C₀)⁻¹),
    let U := F.family (hs.trans hle)
    ∃ (M : ∀ t, Models D (U.slice t) K) (R : Bulk s W →L[ℂ] Bulk s (G W)),
      Besov.Conclusion χ U M L I R ∧
      ∀ {f : ℝ × X → Ambient p q} (e : EnergySpace.Data U (J.bundle U) f), Solved J χ R e A

theorem onFaces {c c₁ c₂ T : ℝ} (hd : D.Clifford) (hΛ : ‖Λ D‖ ≤ 2)
    (hC : 1 ≤ C) (hA : 1 ≤ A) (hl : 1 ≤ L)
    (h₁ : FaceTraces.Actual.{0,u,v} C₀ c₁ C A D J)
    (h₂ : Besov.OnFamilies χ C₀ c₂ K L D I)
    (hc : c ≤ c₁) (hc' : c ≤ c₂) (hle : c₁ ≤ (2*C₀)⁻¹)
    (hT : outputCost C₀ C (FaceTraces.Inputs.faceCost C₀) A L D p q ≤ T) :
    OnFaces.{u,v} χ C₀ c T K L D J I := by
  intro E Y _ _ _ _ _ _ h η s F hs hs'
  let U := F.family (hs.trans hs')
  obtain ⟨N,R,hR⟩ := h₂ U (hs.trans hc')
  obtain ⟨M,hM⟩ := h₁ F (hs.trans hc) hle
  obtain ⟨z,k,S,hz,hk,hS⟩ := hM (Λ D) hΛ
  refine ⟨N,R,hR,?_⟩
  intro f e
  obtain ⟨d,hp,_,hE⟩ := hS.energy e
  have hb := zero_le_one.trans (FaceTraces.Inputs.faceCost_one F.one)
  refine Solved.mono J (apply_face J F (hs.trans hs') S hd (zero_le_one.trans hC)
    hΛ hb (zero_le_one.trans hA) (zero_le_one.trans hl) hz ?_ hR e d hp hE) hT
  intro t
  simpa only [Bilinear.kappa_eq] using hk t

theorem correction (χ : Cutoff) (h₀ : 1 ≤ C₀) :
    ∃ c A K L : ℝ, 0 < c ∧ c ≤ (2*C₀)⁻¹ ∧ 1 ≤ A ∧ 1 ≤ K ∧ 1 ≤ L ∧
      OnFaces.{u,v} χ C₀ c A K L block₁ FaceTraces.first Besov.entries₁ ∧
      OnFaces.{u,v} χ C₀ c A K L block₂ FaceTraces.second Besov.entries₂ := by
  obtain ⟨c,C,a,hc,hle,hC,ha,H₁,H₂⟩ := FaceTraces.face_traces.{u,v} χ h₀
  obtain ⟨c',K,L,hc',_,hK,hL,G₁,G₂⟩ := Slice.besov χ h₀
  let b := FaceTraces.Inputs.faceCost C₀
  let r := outputCost C₀ C b a L block₁ (fun _ => 0) FaceTraces.Lists.q₁
  let r' := outputCost C₀ C b a L block₂ (fun _ => 0) FaceTraces.Lists.q₂
  refine ⟨min c c',max 1 (max r r'),K,L,lt_min hc hc',(min_le_left _ _).trans hle,
    le_max_left _ _,hK,hL,?_,?_⟩
  · exact onFaces _ clifford₁ Λ_bound.1 hC ha hL H₁ G₁ (min_le_left _ _) (min_le_right _ _)
      hle (le_max_of_le_right (le_max_left _ _))
  exact onFaces _ clifford₂ Λ_bound.2 hC ha hL H₂ G₂ (min_le_left _ _) (min_le_right _ _)
    hle (le_max_of_le_right (le_max_right _ _))

end Curvature.Optical.Massive.Correction
