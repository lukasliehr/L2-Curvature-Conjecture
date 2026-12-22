import Curvature.Optical.Massive.Correction.Bilinear.Bulk
import Curvature.Optical.Massive.Correction.Spatial

/-!
# The mixed error for four order-one paths

Step 3 of `st:a16-massive:correction`. Take joint versions of the
four paths. Their energy estimates are applied to the underlying
real component spaces and give a single joint differentiated list
representing the prescribed mixed error on almost every slice.
-/

open Filter MeasureTheory Set Module Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Massive.Correction.Bilinear

open Sharp (X time slab Cutoff)
open Sharp.Euclidean (energy)
open EnergyProduct (Base restrict)
open Sobolev (L2Class Hs Gradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)

attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 650000

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s C₀ h η : ℝ} (F : Face C₀ h η s E M) (hc : h + η ≤ (2*C₀)⁻¹)
    (C : Cutoff) {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W] (D : Block W)

include hc in
theorem paths
    (dχ : EnergySpace.Components s (F.list F.χ))
    (dζ : EnergySpace.Components s (F.list F.zeta))
    {G Z₁ Z₂ : Time s → Hs 1 2 (Gradient 2 W)} {Ξ : Time s → Hs 1 2 W}
    (hG : MemLp G 2 (intervalMeasure s)) (h₁ : MemLp Z₁ 2 (intervalMeasure s))
    (h₂ : MemLp Z₂ 2 (intervalMeasure s)) (hΞ : MemLp Ξ 2 (intervalMeasure s)) :
    ∃ V : Base → Gradient 2 W, MemLp V 2 (slab s) ∧ MemLp (D.A ∘ V) 2 (slab s) ∧
      (∀ᵐ t : Time s ∂intervalMeasure s, (fun x => V (t,x)) =ᵐ[volume] fun x =>
        error D (F.n (t,x)) (F.list F.χ (t,x)) (Hs.physical zero_le_one (G t) x)
          (Hs.physical zero_le_one (Z₁ t) x) (Hs.physical zero_le_one (Z₂ t) x)
          (Increment.zeta F.toSetting (t,x)) (Hs.physical zero_le_one (Ξ t) x)) ∧
      eLpNorm V 2 (slab s) + Xq C .two (restrict s V) + Xq C .two (restrict s (D.A ∘ V)) ≤
        ENNReal.ofReal (cost D C₀) * (energy s (F.list F.χ) + energy s (F.list F.zeta)) *
          (eLpNorm G 2 (intervalMeasure s) + eLpNorm Z₁ 2 (intervalMeasure s) +
            eLpNorm Z₂ 2 (intervalMeasure s) + eLpNorm Ξ 2 (intervalMeasure s)) := by
  obtain ⟨g,u,mg,hg,ng,eg⟩ := Correction.spatial F.time.1.le hG
  obtain ⟨f₁,v₁,m₁,hf₁,n₁,e₁⟩ := Correction.spatial F.time.1.le h₁
  obtain ⟨f₂,v₂,m₂,hf₂,n₂,e₂⟩ := Correction.spatial F.time.1.le h₂
  obtain ⟨ξ,y,mξ,hξ,nξ,eξ⟩ := Correction.spatial F.time.1.le hΞ
  obtain ⟨hv,ha,hn⟩ := bulk F hc C D dχ dζ mg.aestronglyMeasurable hg
    m₁.aestronglyMeasurable hf₁ m₂.aestronglyMeasurable hf₂ mξ.aestronglyMeasurable hξ
  rw [ng,n₁,n₂,nξ] at hn
  refine ⟨field F D g f₁ f₂ ξ,hv,ha,?_,hn⟩
  filter_upwards [eg,e₁,e₂,eξ] with t ht ht₁ ht₂ htξ
  filter_upwards [ht,ht₁,ht₂,htξ] with x hx hx₁ hx₂ hxξ
  rw [field,hx,hx₁,hx₂,hxξ]

end Curvature.Optical.Massive.Correction.Bilinear
