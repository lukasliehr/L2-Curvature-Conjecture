import Curvature.FIO.Cubes.Transfer
import Curvature.FIO.Oscillation

/-!
# Scalar cutoff maps on the full spectral Hilbert space

Lemma 26.5 (`fio:cubes`). Use one majorant for the two signs and
all scales. This also supplies a common operator norm bound on
the extensions from the dense bounded-frequency subspace.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real RealInnerProductSpace ContDiff Topology ComplexConjugate
noncomputable section

namespace Curvature.FIO.Branch.Data

open Initial.Bounds (D)
open Initial.Differentiate (normalization)
open Initial.PhaseExponential (e)
open Fourier.Normalization (representative)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable (d : Data) (σ : Sign) (N : Scale)

theorem gram_majorant :
    ∃ (χ : X → ℝ) (C : ℝ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x ∈ d.K, χ x = 1) ∧ 0 < C ∧
      ∀ σ N ξ ζ, ‖d.gram χ σ N ξ ζ‖ ≤ CubeKernel.weight C (ξ-ζ) := by
  obtain ⟨χ,hχ,hk,he⟩ := d.exists_cutoff
  obtain ⟨C,hC,hb⟩ := d.gram_bound χ hχ hk
  refine ⟨χ,C,hχ,hk,he,hC,fun s n ξ ζ => ?_⟩
  rw [CubeKernel.weight_eq]
  exact hb s n ξ ζ

theorem regularized_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ σ N (f : D), ‖d.regularized σ N f‖ ≤ K * ‖f.val‖ := by
  obtain ⟨χ,C,hχ,hk,he,hC,hb⟩ := d.gram_majorant
  exact d.upper hχ hk he hC.le hb

theorem extension_eq (f : D) : d.extension σ N f.val = d.regularized σ N f := by
  obtain ⟨_,_,hb⟩ := d.regularized_bound
  exact d.extend_eq_of_bound σ N (hb σ N) f

theorem extension_ae (f : D) : ⇑(d.extension σ N f.val) =ᵐ[volume] d.M σ N f := by
  rw [extension_eq]
  exact d.regularized_ae σ N f

theorem extension_bound : ∃ K : ℝ, 0 < K ∧ ∀ σ N, ‖d.extension σ N‖ ≤ K := by
  obtain ⟨K,hK,hb⟩ := d.regularized_bound
  exact ⟨K,hK,fun s n => d.extend_norm_of_bound s n hK.le (hb s n)⟩

theorem extension_existsUnique :
    ∃! M : Scalar →L[ℂ] Scalar, ∀ f : D, ⇑(M f.val) =ᵐ[volume] d.M σ N f :=
  ⟨d.extension σ N,d.extension_ae σ N,d.extension_unique σ N⟩

end Curvature.FIO.Branch.Data
