import Curvature.Sharp.SquareSum.Convergence
import Curvature.Sharp.Resolution.Data

/-!
# Reconstruction of the original Sobolev and physical classes

The same finite sums are read in Hˢ and in L² through their
common Fourier representatives. For nonpositive order the
canonical L² inclusion sends every block to the corresponding
element of the original Sobolev space.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

variable (C : Cutoff) {s : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def inOrderSum (J : ℕ) (f : H s E) := ∑ j ∈ Finset.range (J+1), inOrder C j f

theorem inOrderSum_norm (J : ℕ) (f : H s E) : ‖inOrderSum C J f‖ ≤ ‖f‖ :=
  inOrder_norm C _ f

theorem inOrderSum_tendsto (f : H s E) :
    Tendsto (fun J => inOrderSum C J f) atTop (𝓝 f) :=
  (inOrder_hasSum C f).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

variable [CompleteSpace E]

theorem inOrder_eq (j : ℕ) (f : H s E) :
    (inOrder C j f).frequency =ᵐ[volume] (𝓕 (block C j f) : L2Class 2 E) :=
  (inOrder_frequency C j f).trans (block_fourier C j f).symm

theorem finite_eq (A : Finset ℕ) (f : H s E) :
    (∑ j ∈ A, inOrder C j f).frequency =ᵐ[volume]
      (𝓕 (∑ j ∈ A, block C j f) : L2Class 2 E) := by
  refine EventuallyEq.trans ?_ (finite_fourier C A f).symm
  have he : (∑ j ∈ A, inOrder C j f).stored = ∑ j ∈ A, (inOrder C j f).stored :=
    map_sum (Hs.store s 2 E) _ _
  filter_upwards [stored_sum C (fun j => (inOrder C j f).stored) f.stored
    (fun j => inOrder_stored C j f) A] with ξ hξ
  rw [Hs.frequency,he,hξ,Hs.frequency,smul_comm]

theorem inOrderSum_eq (J : ℕ) (f : H s E) :
    (inOrderSum C J f).frequency =ᵐ[volume] (𝓕 (partialSum C J f) : L2Class 2 E) := by
  rw [partialSum_eq]
  exact finite_eq C _ f

theorem hSize_partialSum (J : ℕ) (f : H s E) :
    hSize s (𝓕 (partialSum C J f) : L2Class 2 E) ≤ ‖f‖ₑ := by
  rw [← hSize_congr s (inOrderSum_eq C J f),hSize_frequency]
  exact enorm_le_iff_norm_le.mpr (inOrderSum_norm C J f)

theorem l2_block (j : ℕ) (f : H (-2) E) : l2 E (block C j f) = inOrder C j f :=
  Hs.frequency_ext ((frequency_l2 _).trans (inOrder_eq C j f).symm)

theorem l2_block_hasSum (f : H (-2) E) : HasSum (fun j => l2 E (block C j f)) f := by
  simp only [l2_block]
  exact inOrder_hasSum C f

theorem l2_partialSum_tendsto (f : H (-2) E) :
    Tendsto (fun J => l2 E (partialSum C J f)) atTop (𝓝 f) := by
  simp only [partialSum_eq,map_sum,l2_block]
  exact inOrderSum_tendsto C f

theorem project_hasSum (u : L2Class 2 E) : HasSum (fun j => project C j u) u := by
  let F := Lp.fourierTransformₗᵢ X E
  have hs := stored_reconstruction C (fun j => F (project C j u)) (F u) (fun j => project_fourier C j u)
  have ht := hs.map F.symm.toContinuousLinearEquiv.toContinuousLinearMap F.symm.continuous
  simpa only [ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    Function.comp_def,LinearIsometryEquiv.symm_apply_apply] using ht

theorem projectLow_tendsto (u : L2Class 2 E) :
    Tendsto (fun J => projectLow C J u) atTop (𝓝 u) := by
  simp only [projectLow_eq]
  exact (project_hasSum C u).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem project_sum_norm (A : Finset ℕ) (u : L2Class 2 E) :
    ‖∑ j ∈ A, project C j u‖ ≤ ‖u‖ := by
  let F := Lp.fourierTransformₗᵢ X E
  rw [← F.norm_map,map_sum]
  exact (stored_contraction C _ (F u) (fun j => project_fourier C j u) A).trans_eq (F.norm_map _)

end Curvature.Sharp
