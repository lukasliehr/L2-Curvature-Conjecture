import Curvature.DivCurl.Components.Norm
import Curvature.ReferenceLapse.Low.Length

/-!
# The length of an array of scalars

For `st:fd154-3:smooth-hessians`. The length `|X|` of a smooth array and the length `|dX|` of its
entrywise differential satisfy `|d|X|²| ≤ 2|X||dX|`. Hence the Sobolev inequality and the supremum
bound for lengths with smooth square apply to arrays, with no factor from their size.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.ReferenceLapse

open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_sq)
open Harmonic (X)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {κ : Type*} {V : κ → M → ℝ}

/-- The differential of a finite sum of smooth functions. -/
theorem differentialNorm_sum (s : Finset κ) (hV : ∀ k, ContMDiff I ℝ₀ ∞ (V k)) (x : M) :
    hg.differentialNorm (fun y => ∑ k ∈ s, V k y) x ≤ ∑ k ∈ s, hg.differentialNorm (V k) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := differentialNorm_scale hg (a := fun _ : M => (0:ℝ)) (b := fun _ : M => (0:ℝ))
      (x := x) (c := 0) fun v => by
        rw [zero_mul,mvfderiv_const]
        rfl
    rw [h,abs_zero,zero_mul]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h₁ : MDifferentiableAt I ℝ₀ (fun y => ∑ k ∈ s, V k y) x :=
      (ContMDiff.sum fun k _ => hV k).mdifferentiable (by simp) x
    exact (differentialNorm_add hg ((hV a).mdifferentiable (by simp) x) h₁).trans
      (add_le_add_right ih _)

/-- The pair `(|X|,|dX|)` of an array. -/
theorem Length.array [Fintype κ] (hV : ∀ k, ContMDiff I ℝ₀ ∞ (V k)) :
    Length hg (fun x => arrayNorm fun k => V k x)
      (fun x => arrayNorm fun k => hg.differentialNorm (V k) x) where
  nonneg x := arrayNorm_nonneg _
  bound x := arrayNorm_nonneg _
  smooth := by
    simp only [arrayNorm_sq]
    exact ContMDiff.sum fun k _ => (hV k).pow 2
  continuous := (continuous_finsetSum _ fun k _ =>
    ((Length.gradient hg (hV k)).continuous_left).pow 2).sqrt
  deriv x := by
    simp only [arrayNorm_sq]
    refine (differentialNorm_sum hg Finset.univ (fun k => (hV k).pow 2) x).trans ?_
    have h₁ (k : κ) : hg.differentialNorm (fun y => V k y ^ 2) x ≤
        2 * (|V k x| * hg.differentialNorm (V k) x) := by
      have h := (hV k).mdifferentiable (by simp) x
      have he : (fun y => V k y ^ 2) = V k * V k := funext fun y => sq _
      rw [he,two_mul]
      exact differentialNorm_mul hg h h
    refine (Finset.sum_le_sum fun k _ => h₁ k).trans ?_
    rw [← Finset.mul_sum,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have h₂ := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k => |V k x|)
      fun k => hg.differentialNorm (V k) x
    simp only [sq_abs] at h₂
    exact h₂

end Curvature.ReferenceLapse
