import Curvature.Extension.Radial.WeightedConvolution
import Curvature.Sobolev.ComplexTests

/-!
# Scalar entries of a real or complex operator-valued kernel

We regard the underlying finite-dimensional spaces as real, then embed
each real coordinate isometrically in the complex scalars. This uses the
same scalar Fourier argument for real and complex coefficients. The
ambient field is retained for the linearity of the resulting operation.
-/

open Filter MeasureTheory Module
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Radial

open Sobolev

variable {𝕂 : Type*} [RCLike 𝕂] {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace 𝕂 E] [NormedSpace 𝕂 F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕂 E] [IsScalarTower ℝ 𝕂 F]

def arrayConvolve (K : X → E →L[𝕂] F) (f : X → E) (x : X) : F :=
  ∫ y, K (x-y) (f y)

theorem lowerKernel_comp {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    [NormedSpace ℝ U] [NormedSpace ℝ V] {K : X → U} (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x)
    (Q : U →L[ℝ] V) (γ : MultiIndex 3) :
    lowerKernel γ (Q ∘ K) = Q ∘ lowerKernel γ K := by
  funext x
  by_cases hx : x = 0
  · simp [hx]
  have hc' (z : X) (hz : z ≠ 0) : ContDiffAt ℝ ∞ (Q ∘ K) z :=
    Q.contDiff.contDiffAt.comp z (hc z hz)
  rw [lowerKernel_iterated hc' γ hx, Function.comp_apply, lowerKernel_iterated hc γ hx,
    Q.iteratedFDeriv_comp_left (hc _ hx)
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl (coordinateDirections γ).length)]
  rfl

namespace Entries

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

abbrev Index (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] :=
  Fin (finrank ℝ E) × Fin (finrank ℝ F)

def input (i : Index E F) : E →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (((finBasis ℝ E).coord i.1).toContinuousLinearMap)

def output (i : Index E F) : ℂ →L[ℝ] F :=
  Complex.reCLM.smulRight (finBasis ℝ F i.2)

def entry (𝕂 : Type*) [RCLike 𝕂] [NormedSpace 𝕂 E] [NormedSpace 𝕂 F]
    [IsScalarTower ℝ 𝕂 E] [IsScalarTower ℝ 𝕂 F] (i : Index E F) :
    (E →L[𝕂] F) →L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp (((finBasis ℝ F).coord i.2).toContinuousLinearMap)).comp
    ((ContinuousLinearMap.apply ℝ F (finBasis ℝ E i.1)).comp
      (ContinuousLinearMap.restrictScalarsL 𝕂 E F ℝ ℝ))

theorem reconstruct (A : E →L[𝕂] F) (v : E) :
    A v = ∑ i : Index E F, output i (entry 𝕂 i A * input i v) := by
  let b := finBasis ℝ E
  let c := finBasis ℝ F
  rw [Fintype.sum_prod_type]
  conv_lhs => rw [← b.sum_repr v, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [A.map_smul_of_tower]
  conv_lhs => rw [← c.sum_repr (A (b i)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change b.repr v i • c.repr (A (b i)) j • c j =
    ((↑(c.repr (A (b i)) j) : ℂ) * ↑(b.repr v i)).re • c j
  rw [smul_smul, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

theorem scalar_gain {d : ℕ} {K : X → E →L[𝕂] F}
    (hd : d=1 ∨ d=2) (hK : Homogeneous ((d : ℤ)-3) K)
    (h0 : K 0 = 0) (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x) (i : Index E F) :
    WeightedGain d (entry 𝕂 i ∘ K) := by
  refine weighted_convolution hd ?_ (by simp [h0]) fun x hx =>
    (entry 𝕂 i).contDiff.contDiffAt.comp x (hc x hx)
  intro t ht x hx
  simp only [Function.comp_apply, hK t ht x hx, map_smul]

theorem convolve_sum {K : X → E →L[𝕂] F} {f : X → E}
    (h : ∀ i : Index E F, ∀ᵐ x, Integrable (fun y => (entry 𝕂 i ∘ K) (x-y) *
      (input i ∘ f) y)) :
    (∀ᵐ x, Integrable (fun y => K (x-y) (f y))) ∧
    arrayConvolve K f =ᵐ[volume]
      (fun x => ∑ i : Index E F, output i (convolve (entry 𝕂 i ∘ K) (input i ∘ f) x)) := by
  apply eventually_and.mp
  filter_upwards [ae_all_iff.mpr h] with x hx
  let G := fun (i : Index E F) (y : X) => (entry 𝕂 i ∘ K) (x-y) * (input i ∘ f) y
  have hi (i : Index E F) : Integrable (fun y => output i (G i y)) :=
    (output i).integrable_comp (hx i)
  have he : (fun y => K (x-y) (f y)) =
      (fun y => ∑ i : Index E F, output i (G i y)) :=
    funext fun _ => reconstruct _ _
  unfold arrayConvolve
  rw [he, integral_finsetSum _ (fun i _ => hi i)]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), Finset.sum_congr rfl fun i _ => ?_⟩
  rw [convolve_swap]
  exact (output i).integral_comp_comm (hx i)

end Entries

end Curvature.Extension.Radial
