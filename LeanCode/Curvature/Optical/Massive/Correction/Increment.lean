import Curvature.Optical.Massive.Correction.Increment.Limit
import Curvature.Optical.Massive.Correction.Increment.Operator

/-!
# Time variation of the corrected operator

For `st:a16-massive:correction`, step 1, `operator` controls the
increment on each fixed input supplied by the corrected inverse.
For the subsequent product rule, whenever a fixed-input derivative
exists in the spatial pivot it is represented by the same coefficient
formula. The latter identification needs no supremum or fourth norm.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Massive.Correction.Increment

open Sharp (X)
open Heat.Parameter (Time)
open Sobolev (Gradient Hs HasWeakGradient L2Class)
open Graph (Models)
open FaceTraces (CovectorData L V)

attribute [local instance] InnerProductSpace.complexToReal

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
    {C₀ h η s B C : ℝ} (H : Face C₀ h η s E Y) (hc : h + η ≤ (2*C₀)⁻¹)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] (D : Block W)
    {M : ∀ t, Models D ((H.family hc).slice t) C} {z : CovectorData s B}
    (hz : ∀ t, ⇑(FaceTraces.value (z.z t)) =ᵐ[volume] fun x => zeta H.toSetting (t,x))
    {u : V W} {p d : L2Class 2 (Gradient 2 W)} {clock : ℝ → Time s} {t : ℝ}

include hz in
theorem operator_derivative (hp : HasWeakGradient ⊤ (Hs.physical zero_le_one u) p)
    (hclock : ∀ᶠ r in 𝓝 t, (clock r).val = r)
    (hd : HasDerivAt (fun r => L (M (clock r)) (Λ D) (z.z (clock r)) u) d t) :
    ⇑d =ᵐ[volume] fun x =>
      rates H.toSetting D (Hs.physical zero_le_one u x) (p x) (t,x) := by
  refine limit (F := fun r x =>
    values H.toSetting D (Hs.physical zero_le_one u x) (p x) (clock r,x))
    (fun r => values_ae H hc D (M := M) hz hp (clock r)) hd (fun x => ?_)
  have hn : Icc (0:ℝ) s ∈ 𝓝 t :=
    hclock.mono fun r hr => by rw [← hr]; exact (clock r).property
  have ht := derivative H.toSetting D (z := (t,x)) (ClosedData.mem (mem_of_mem_nhds hn))
    (Hs.physical zero_le_one u x) (p x)
  exact (ht.hasDerivAt hn).congr_of_eventuallyEq
    (hclock.mono fun r hr => by simp only [hr])

end Curvature.Optical.Massive.Correction.Increment
