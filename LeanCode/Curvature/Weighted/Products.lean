import Curvature.Weighted.Products.Multiplier
import Curvature.Weighted.Ordered

/-!
# Pointwise decay and products of weighted fields

`sc:weighted:products`. The pointwise representative and its exterior
limit are `MemWeighted.pointwise`. Parts (2), (4) and (6) use
`MemWeighted.two_mul_two`, `one_mul_one` and `two_mul_one`, with the same
finite `productConstant`. Part (3) is `weightedNorm_mono_weight` and
`MemWeighted.mono_weight`. Below we express the three interpolation
inequalities of (5) with the ordered gradient and give the array
version of (2) for arbitrary orthonormal coordinates.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

namespace Curvature.Weighted

section Ordered

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Strings of length one count each coordinate direction once. -/
theorem gradient_eq_ordered (Ω : Region) (f : X → E) (x : X) :
    ‖gradient Ω f x‖ = ‖ordered Ω 1 f x‖ := by
  let e : Fin 3 ≃ StringIndex 1 :=
    ⟨fun i _ => i, fun σ => σ 0, fun _ => rfl, fun σ => funext fun i =>
      congrArg σ (Subsingleton.elim _ _)⟩
  have he (i : Fin 3) : multiplicity (e i) = Mixed.unitIndex i := by
    funext j
    by_cases h : i = j
    · subst j
      simp [e, multiplicity, Mixed.unitIndex, List.ofFn_succ]
    · simp [e, multiplicity, Mixed.unitIndex, List.ofFn_succ, h, Ne.symm h]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Sobolev.gradient_norm_sq, ordered_norm_sq, ← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun i _ => by rw [he]; rfl

theorem weighted_gradient_eq_ordered (Ω : Region) (f : X → E) (t : ℝ) :
    eLpNorm (powWeight t (gradient Ω f)) 2 volume =
      eLpNorm (powWeight t (ordered Ω 1 f)) 2 volume := by
  apply eLpNorm_congr_norm_ae
  exact Eventually.of_forall fun x => by rw [powWeight_norm, powWeight_norm, gradient_eq_ordered]

end Ordered

theorem MemWeighted.interpolation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : X → E} {δ : ℝ} (hf : MemWeighted ⊤ 1 δ f) :
    let t := -δ - 1 / 2
    let B := eLpNorm (powWeight (t - 1) f) 2 volume
    let A := ENNReal.ofReal (4 / Real.sqrt 3) *
      (eLpNorm (powWeight t (ordered ⊤ 1 f)) 2 volume + ENNReal.ofReal |t| * B)
    eLpNorm (powWeight t f) 6 volume ≤ A ∧
    eLpNorm (powWeight (t - 1 / 2) f) 3 volume ≤ B ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) ∧
    eLpNorm (powWeight (t - 1 / 4) f) 4 volume ≤ B ^ (1 / 4 : ℝ) * A ^ (3 / 4 : ℝ) := by
  dsimp only
  rw [← weighted_gradient_eq_ordered]
  exact ⟨hf.six.2, hf.three, hf.four⟩

section Coordinates

variable {ι κ 𝕜 E F : Type*} [Fintype ι] [Fintype κ] [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedSpace ℝ E]
    [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F]
    [IsScalarTower ℝ 𝕜 F] [CompleteSpace F]
    {Ω : Region} {s : ℕ} {f : X → E} {g : X → F} {δ γ : ℝ}

theorem MemWeighted.coordinate_bound (hf : MemWeighted Ω s δ f)
    (b : OrthonormalBasis ι 𝕜 E) (i : ι) :
    MemWeighted Ω s δ (fun x => coordinate b i (f x)) ∧
      weightedNorm Ω s δ (fun x => coordinate b i (f x)) ≤ weightedNorm Ω s δ f := by
  refine ⟨(memWeighted_iff_coordinates b).mp hf i, le_of_sq_eNorm ?_⟩
  rw [weightedNorm_sq, weightedNorm_sq, normSq_coordinates b hf.1]
  exact Finset.single_le_sum (f := fun j => normSq Ω s δ (fun x => coordinate b j (f x)))
    (fun _ _ => zero_le) (Finset.mem_univ i)

/-- The product of any two components has a bound by the two full array norms. -/
theorem MemWeighted.component_product (hf : MemWeighted ⊤ 2 δ f) (hg : MemWeighted ⊤ 2 γ g)
    (b : OrthonormalBasis ι 𝕜 E) (c : OrthonormalBasis κ 𝕜 F) (i : ι) (j : κ) :
    let h := fun x => coordinate b i (f x) * coordinate c j (g x)
    MemWeighted ⊤ 2 (δ + γ) h ∧ weightedNorm ⊤ 2 (δ + γ) h ≤
      productConstant δ γ * weightedNorm ⊤ 2 δ f * weightedNorm ⊤ 2 γ g := by
  obtain ⟨hi, hbi⟩ := hf.coordinate_bound b i
  obtain ⟨hj, hbj⟩ := hg.coordinate_bound c j
  obtain ⟨h, hb⟩ := hi.two_mul_two hj
  exact ⟨h, hb.trans (mul_le_mul' (mul_le_mul_right hbi _) hbj)⟩

end Coordinates
end Curvature.Weighted
