import Curvature.Optical.Massive.Correction.Energy.Extra
import Curvature.Optical.Massive.Correction.Differentiation.Input
import Curvature.Optical.Massive.Correction.Bilinear.Apply
import Curvature.Optical.Massive.Correction.Costs
import Curvature.Optical.Massive.Correction.Energy.Inclusion

/-!
# The corrected time estimate in the two bundle encodings

The input derivative and the derivative of the output must be the
ones in the indicated energy records. The two identities in the
spatial lists impose that requirement on the joint bulk classes.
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

def Solved (χ : Cutoff) {F : Family C₀ h η s} (R : Bulk s W →L[ℂ] Bulk s (G W))
    (e : EnergySpace.Data F (J.bundle F) f) (B : ℝ) : Prop :=
  ∃ (y : ℝ × X → G W) (out : EnergySpace.Data F (J.extra.bundle F) (J.extra.incl ∘ y))
    (P : Bulk s W) (U err : Bulk s (G W)),
      (∀ᵐ t : Time s ∂intervalMeasure s, (fun x => J.incl (slice volume P t x)) =ᵐ[volume]
        fun x => e.components.derivative (t,x)) ∧
      (∀ᵐ t : Time s ∂intervalMeasure s, (fun x => J.extra.incl (slice volume U t x)) =ᵐ[volume]
        fun x => out.components.derivative (t,x)) ∧
      R P = U + err ∧ out.size + Xq χ .two err ≤ ENNReal.ofReal B * e.size

omit [CompleteSpace W] in
theorem Solved.mono {F : Family C₀ h η s} {e : EnergySpace.Data F (J.bundle F) f}
    (H₀ : Solved J χ R e A) (ha : A ≤ K) : Solved J χ R e K := by
  obtain ⟨y,out,P,U,err,hp,hu,hr,hb⟩ := H₀
  exact ⟨y,out,P,U,err,hp,hu,hr,hb.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ha) _)⟩

def outputCost (C₀ C b A L : ℝ) (D : Block W) (p q : ι → ℕ) :=
  constant A (Increment.cost C₀ D) (Bilinear.applyCost D C₀)
    (4 * FaceTraces.LCost C b + 1) (Energy.cost C₀ p (Slot.more q)) L

end Curvature.Optical.Massive.Correction
