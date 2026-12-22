import Curvature.Optical.Massive.Correction.Increment
import Curvature.Optical.Massive.Correction.Differentiation.Solution

/-!
# Frozen solution increments on the actual face

Use the simultaneous fixed-space representatives of the face-trace
lemma at the left endpoint. The resulting constant retains its factor
of η, including when that parameter vanishes.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Massive.Correction.Increment

open Sharp (Cutoff)
open Graph (Models)
open FaceTraces (CovectorData System Estimates)
open Differentiation (IncrementBound)

attribute [local instance] InnerProductSpace.complexToReal

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
    {C₀ h η s N B C m : ℝ} (H : Face C₀ h η s E Y) (hc : h + η ≤ (2*C₀)⁻¹) (χ : Cutoff)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] (D : Block W)
    {M : ∀ t, Models D ((H.family hc).slice t) C} {z k : CovectorData s B}
    (hz : ∀ t, ⇑(FaceTraces.value (z.z t)) =ᵐ[volume] fun x => zeta H.toSetting (t,x))
    {S : System (H.family hc) M (Λ D) z} {d : FaceTraces.Data s W m}

include χ hz in
theorem solution (e : Estimates S k d N) : IncrementBound S d (cost C₀ D * η * N) :=
  fun a _ hab => operator H hc χ D (M := M) (z := z) hz (e.sup a) hab

include χ hz in
theorem solution_uniform (e : Estimates S k d N) : IncrementBound S d (cost C₀ D * N) := by
  intro a b hab
  refine (solution H hc χ D hz e a b hab).trans ?_
  have hη := (H.slices a).size.2
  obtain ⟨p,v,w,_,_,_,_,_,h⟩ := e.sup a
  have hn := (add_nonneg (add_nonneg (add_nonneg (norm_nonneg _) lpNorm_nonneg)
    lpNorm_nonneg) (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans h
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (cost_nonneg D H.one) hη) hn)
    (sub_nonneg.mpr hab)

end Curvature.Optical.Massive.Correction.Increment
