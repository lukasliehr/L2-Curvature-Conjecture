import Curvature.Geometry.Scaling.Norms
import Curvature.Geometry.BorelNorm.Jets

/-!
# Curvature and Ricci jet norms under rescaling

For `st:sequence:scaling` the ambient curvature derivative has four
initial covariant slots. We take all its derivatives before evaluating
at points of the inclusion, without restricting any slots to the slice.
The intrinsic Ricci derivative has two initial covariant slots.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Scaling

variable {r : ℝ}

section Pointwise

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {g : BilinearField I M}
    (hg : SmoothMetric I g) (hr : 0 < r) (hh : SmoothMetric I ((r ^ 2)⁻¹ • g))

include hr

theorem ricci_tensor_scale (j : ℕ) (x : M) :
    hh.ricciJetTensor j x = hg.ricciJetTensor j x := by
  have he : hh.ricciJet j = hg.ricciJet j :=
    hg.ricciJet_scale (by positivity : 0 < (r ^ 2)⁻¹) j
  unfold SmoothMetric.ricciJetTensor
  rw [he]

theorem curvature_tensor_scale (j : ℕ) (x : M) :
    hh.jetTensor j x = (r ^ 2)⁻¹ • hg.jetTensor j x := by
  have he : hh.jet j = (r ^ 2)⁻¹ • hg.jet j :=
    hg.jet_scale (by positivity : 0 < (r ^ 2)⁻¹) j
  unfold SmoothMetric.jetTensor
  rw [he, Pi.smul_apply, ContinuousMultilinearMap.toMultilinearMap_smul, map_smul]

end Pointwise

section Ricci

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {g : BilinearField 𝓘(ℝ,E) M}

theorem ricci_scaling (b : OrthonormalBasis (Fin 3) ℝ E) (hg : IsRiemannian 𝓘(ℝ,E) g)
    (hr : 0 < r) (hh : IsRiemannian 𝓘(ℝ,E) ((r ^ 2)⁻¹ • g)) (j : ℕ) (A : Set M) :
    eLpNorm (fun x => hh.tensorNorm (hh.ricciJetTensor j x)) 2 ((hh.volumeMeasure b).restrict A) =
      ENNReal.ofReal (r ^ ((j:ℝ) + 1/2)) *
        eLpNorm (fun x => hg.tensorNorm (hg.ricciJetTensor j x)) 2
          ((hg.volumeMeasure b).restrict A) := by
  refine l2_of_length hr (SpatialScaling.volume_scale b hg.toSmoothMetric hr) j A fun x => ?_
  rw [ricci_tensor_scale hg.toSmoothMetric hr hh.toSmoothMetric]
  exact tensorNorm_scale hg hr hh _

end Ricci

section Observer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {g : BilinearField I M}
    (hg : IsLorentzian I g) (hr : 0 < r) (hh : IsLorentzian I ((r ^ 2)⁻¹ • g))

include hr in
theorem curvature_norm_scale {x : M} {T : TangentSpace I x} (ht : g x T T = -1)
    (ht' : ((r^2)⁻¹ • g) x (r • T) (r • T) = -1) (j : ℕ) :
    hh.observerNorm ht' (hh.jetTensor j x) =
      r ^ (2+j) * hg.observerNorm ht (hg.jetTensor j x) := by
  rw [curvature_tensor_scale hg.toSmoothMetric hr hh.toSmoothMetric]
  have h := hg.observerNorm_rescale hh hr ht (fun _ _ => rfl)
    (by positivity : 0 ≤ (r^2)⁻¹) (hg.jetTensor j x)
  refine h.trans ?_
  rw [show (r ^ 2)⁻¹ * r ^ (4+j) = r ^ (2+j) by
    rw [show 4+j = 2+(2+j) by omega,pow_add r 2,inv_mul_cancel_left₀ (pow_ne_zero _ hr.ne')]]

include hr in
/-- The measure lives on the parameter space, while all tensor slots
still live in the ambient tangent fibre. -/
theorem curvature_scaling {Z : Type*} [MeasurableSpace Z] {ι : Z → M}
    {T : ∀ x, TangentSpace I (ι x)} (ht : ∀ x, g (ι x) (T x) (T x) = -1)
    (ht' : ∀ x, ((r^2)⁻¹ • g) (ι x) (r • T x) (r • T x) = -1)
    {μ ν : Measure Z} (hμ : ν = ENNReal.ofReal ((r ^ 3)⁻¹) • μ) (j : ℕ) (A : Set Z) :
    hh.observerL2 (j := ι) (T := r • T) ht' (fun x => hh.jetTensor j (ι x)) (ν.restrict A) =
      ENNReal.ofReal (r ^ ((j:ℝ)+1/2)) *
        hg.observerL2 ht (fun x => hg.jetTensor j (ι x)) (μ.restrict A) := by
  rw [hh.observerL2_eq_eLpNorm, hg.observerL2_eq_eLpNorm]
  exact l2_of_length hr hμ j A fun x => curvature_norm_scale hg hr hh (ht x) (ht' x) j

end Observer
end Curvature.Scaling
