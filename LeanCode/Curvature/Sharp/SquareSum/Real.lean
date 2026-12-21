import Curvature.Sharp.SquareSum.Reconstruction

/-!
# Real Sobolev reconstruction and square sums

The subspace involution preserves the order of the input. All
finite truncations have values in the same fixed space, with
exactly the same constants as for the complexified target.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

open Sobolev (Complexified embedL2)

variable (C : Cutoff) {r : ℝ} (s : ℝ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem real_square_sum (f : Hs.realSpace r 2 E) :
    ENNReal.ofReal (1/2 * (14:ℝ) ^ (-2*|s|)) * hSize s f.val.frequency ^ 2 ≤
      ∑' j, ENNReal.ofReal (scale j ^ (2*s)) * ‖realBlock C j f‖ₑ ^ 2 ∧
    (∑' j, ENNReal.ofReal (scale j ^ (2*s)) * ‖realBlock C j f‖ₑ ^ 2) ≤
      ENNReal.ofReal ((14:ℝ) ^ (2*|s|)) * hSize s f.val.frequency ^ 2 := by
  simp only [enorm_realBlock]
  exact square_sum C s f.val

theorem realBlock_estimate (j : ℕ) (f : Hs.realSpace r 2 E) :
    ENNReal.ofReal (scale j ^ s) * ‖realBlock C j f‖ₑ ≤
      ENNReal.ofReal ((14:ℝ)^|s|) * hSize s f.val.frequency := by
  rw [enorm_realBlock]
  exact block_estimate C s j f.val

theorem realEnlarged_estimate (N j : ℕ) (f : Hs.realSpace r 2 E) :
    ENNReal.ofReal (scale j ^ s) * ‖realEnlarged C N j f‖ₑ ≤
      ENNReal.ofReal ((2:ℝ)^(((N:ℝ)+4)*|s|)) * hSize s f.val.frequency := by
  rw [enorm_realEnlarged]
  exact enlarged_estimate C s N j f.val

theorem realLocalized_estimate {N j : ℕ} {u : L2Class 2 E} (h : RealLocalized N j u) :
    hSize s (𝓕 (embedL2 u) : L2Class 2 (Complexified E)) ≤
      ENNReal.ofReal ((2:ℝ)^(((N:ℝ)+4)*|s|) * scale j ^ s) * ‖u‖ₑ := by
  have he : ‖embedL2 u‖ₑ = ‖u‖ₑ := by rw [← ofReal_norm,← ofReal_norm,Sobolev.norm_embedL2]
  exact (localized_estimate s h).trans_eq (congrArg (_ * ·) he)

omit [FiniteDimensional ℝ E] in
theorem inOrder_real (j : ℕ) (f : Hs.realSpace r 2 E) :
    inOrder C j f.val ∈ Hs.realSpace r 2 E := by
  apply (Hs.mem_realSpace_iff_ae _ (inOrder_frequency C j f.val)).mpr
  have he := (Hs.mem_realSpace_iff_ae f.val EventuallyEq.rfl).mp f.property
  filter_upwards [he] with ξ hξ
  rw [p_neg,map_smul,hξ]

omit [FiniteDimensional ℝ E] in
def realInOrder (j : ℕ) (f : Hs.realSpace r 2 E) : Hs.realSpace r 2 E :=
  ⟨inOrder C j f.val,inOrder_real C j f⟩

omit [FiniteDimensional ℝ E] in
theorem realInOrder_hasSum (f : Hs.realSpace r 2 E) :
    HasSum (fun j => realInOrder C j f) f := by
  change Tendsto (fun A : Finset ℕ => ∑ j ∈ A, realInOrder C j f) atTop (𝓝 f)
  apply tendsto_subtype_rng.mpr
  simp only [Submodule.coe_sum]
  exact inOrder_hasSum C f.val

omit [FiniteDimensional ℝ E] in
theorem realInOrder_sum_norm (A : Finset ℕ) (f : Hs.realSpace r 2 E) :
    ‖∑ j ∈ A, realInOrder C j f‖ ≤ ‖f‖ := by
  change ‖(∑ j ∈ A, realInOrder C j f).val‖ ≤ ‖f.val‖
  rw [Submodule.coe_sum]
  exact inOrder_norm C A f.val

theorem realInOrder_partial (J : ℕ) (f : Hs.realSpace r 2 E) :
    (∑ j ∈ Finset.range (J+1), realInOrder C j f).val.frequency =ᵐ[volume]
      (𝓕 (embedL2 (realPartialSum C J f)) : L2Class 2 (Complexified E)) := by
  rw [Submodule.coe_sum,embed_realPartialSum]
  exact inOrderSum_eq C J f.val

omit [FiniteDimensional ℝ E] in
theorem realInOrder_tendsto (f : Hs.realSpace r 2 E) :
    Tendsto (fun J => ∑ j ∈ Finset.range (J+1), realInOrder C j f) atTop (𝓝 f) :=
  (realInOrder_hasSum C f).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem realProject_hasSum (u : L2Class 2 E) : HasSum (fun j => realProject C j u) u := by
  change Tendsto (fun A : Finset ℕ => ∑ j ∈ A, realProject C j u) atTop (𝓝 u)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := project_hasSum C (embedL2 u)
  change Tendsto (fun A : Finset ℕ => ∑ j ∈ A, project C j (embedL2 u)) atTop (𝓝 (embedL2 u)) at ht
  rw [tendsto_iff_norm_sub_tendsto_zero] at ht
  refine ht.congr' (.of_forall fun A => ?_)
  dsimp only
  rw [← Sobolev.norm_embedL2 (∑ j ∈ A, realProject C j u - u),map_sub,map_sum]
  simp only [embed_realProject]

theorem realProjectLow_tendsto (u : L2Class 2 E) :
    Tendsto (fun J => realProjectLow C J u) atTop (𝓝 u) := by
  simp only [realProjectLow_eq]
  exact (realProject_hasSum C u).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

end Curvature.Sharp
