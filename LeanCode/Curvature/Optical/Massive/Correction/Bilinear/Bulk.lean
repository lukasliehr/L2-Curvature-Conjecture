import Curvature.Optical.Massive.Correction.Bilinear.Formula
import Curvature.Optical.Massive.Correction.Bilinear.Estimate

/-!
# The four energy products in the mixed error

Use the real component Hilbert spaces of the fixed block and its
derivative. The leading three terms carry a common lapse factor.
The final term carries the time derivative of the solution instead.
-/

open Filter MeasureTheory Set Module Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Massive.Correction.Bilinear

open Sharp (X time slab Cutoff)
open Sharp.Euclidean (energy)
open EnergyProduct (Base restrict First)
open Sobolev (Gradient)

attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 650000

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s C₀ h η : ℝ} (F : Face C₀ h η s E M) (hc : h + η ≤ (2*C₀)⁻¹)
    (C : Cutoff) {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (D : Block W)

def cost (D : Block W) (C₀ : ℝ) :=
  (1 + ‖D.A.restrictScalars ℝ‖) *
    (lapseCost C₀ * (factor (T₁ D) + (factor (act W) + factor (T₂ D))) + factor (twistList D))

theorem cost_nonneg (D : Block W) (h₀ : 1 ≤ C₀) : 0 ≤ cost D C₀ :=
  mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (lapseCost_nonneg h₀)
      (add_nonneg (factor_nonneg (T₁ D)) (add_nonneg (factor_nonneg (act W))
        (factor_nonneg (T₂ D))))) (factor_nonneg (twistList D)))

def field (G Z₁ Z₂ : Base → Gradient 2 W) (Ξ : Base → W) (z : Base) :=
  error D (F.n z) (F.list F.χ z) (G z) (Z₁ z) (Z₂ z) (Increment.zeta F.toSetting z) (Ξ z)

theorem field_eq (G Z₁ Z₂ : Base → Gradient 2 W) (Ξ : Base → W) :
    field F D G Z₁ Z₂ Ξ =
      (fun z => F.n z • (T₁ D (F.list F.χ z) (Z₁ z) -
        (act W (F.list F.χ z) (G z) - T₂ D (F.list F.χ z) (Z₂ z)))) -
        (fun z => twistList D (F.list F.zeta z) (Ξ z)) := by
  funext z
  rw [Pi.sub_apply,twist_zeta F.toSetting D,field,error,mixed]
  congr 2
  abel

include hc in
theorem bulk
    (dχ : EnergySpace.Components s (F.list F.χ))
    (dζ : EnergySpace.Components s (F.list F.zeta))
    {G Z₁ Z₂ : Base → Gradient 2 W} {Ξ : Base → W}
    {U V₁ V₂ : ℝ → First (Gradient 2 W)} {Y : ℝ → First W}
    (mG : AEStronglyMeasurable G (slab s)) (hG : EnergySpace.Spatial s G U)
    (m₁ : AEStronglyMeasurable Z₁ (slab s)) (h₁ : EnergySpace.Spatial s Z₁ V₁)
    (m₂ : AEStronglyMeasurable Z₂ (slab s)) (h₂ : EnergySpace.Spatial s Z₂ V₂)
    (mΞ : AEStronglyMeasurable Ξ (slab s)) (hΞ : EnergySpace.Spatial s Ξ Y) :
    let V := field F D G Z₁ Z₂ Ξ
    MemLp V 2 (slab s) ∧ MemLp (D.A ∘ V) 2 (slab s) ∧
    eLpNorm V 2 (slab s) + Xq C .two (restrict s V) + Xq C .two (restrict s (D.A ∘ V)) ≤
      ENNReal.ofReal (cost D C₀) * (energy s (F.list F.χ) + energy s (F.list F.zeta)) *
        (eLpNorm U 2 (time s) + eLpNorm V₁ 2 (time s) +
          eLpNorm V₂ 2 (time s) + eLpNorm Y 2 (time s)) := by
  let R := energy s (F.list F.χ) + energy s (F.list F.zeta)
  let S := eLpNorm U 2 (time s) + eLpNorm V₁ 2 (time s) +
    eLpNorm V₂ 2 (time s) + eLpNorm Y 2 (time s)
  have hc' : energy s (F.list F.χ) ≤ R := le_self_add
  have hz : energy s (F.list F.zeta) ≤ R := le_add_self
  have ha := Estimate.product C (act W) F.time.1 dχ mG hG hc'
    (show eLpNorm U 2 (time s) ≤ S from le_self_add.trans (le_self_add.trans le_self_add))
  have hb := Estimate.product C (T₁ D) F.time.1 dχ m₁ h₁ hc'
    (show eLpNorm V₁ 2 (time s) ≤ S from le_add_self.trans (le_self_add.trans le_self_add))
  have hd := Estimate.product C (T₂ D) F.time.1 dχ m₂ h₂ hc'
    (show eLpNorm V₂ 2 (time s) ≤ S from le_add_self.trans le_self_add)
  have hh := Estimate.product C (twistList D) F.time.1 dζ mΞ hΞ hz
    (show eLpNorm Y 2 (time s) ≤ S from le_add_self)
  have hk := ((hb.sub (ha.sub hd)).lapse F hc).sub hh
  dsimp only
  rw [field_eq,mul_assoc]
  exact ⟨hk.mem,hk.post (D.A.restrictScalars ℝ)⟩

end Curvature.Optical.Massive.Correction.Bilinear
