import Curvature.Elliptic.DifferenceQuotient.Smooth
import Curvature.Sobolev.Ball.Extension

/-!
# The ordered Hessian and the Laplacian

For `sc:harmonic:interior-H2`, two integrations by parts turn the
square of each mixed partial into the pairing of the corresponding
diagonal entries. The target stays inside the inner product.
-/

open Filter MeasureTheory Set Finset TopologicalSpace
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Harmonic.InteriorHessian

open Sobolev Extension.Ball.Density
open Sobolev.Ball (size size_nonneg size_array)
open Elliptic.DifferenceQuotient (coord coord_smooth size_square)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Opens (Domain 3)} {v : Domain 3 → E}

private theorem mixed (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v)
    (hs : tsupport v ⊆ Ω) (i k : Fin 3) :
    IntegrableOn (fun x => ⟪D₂ v x k k, D₂ v x i i⟫) Ω ∧
    (∫ x in Ω, ‖D₂ v x i k‖ ^ 2) = ∫ x in Ω, ⟪D₂ v x k k, D₂ v x i i⟫ := by
  have hc : CompactIn (Ω : Set (Domain 3)) (coord k v) :=
    ⟨tsupport v, hk, hs, fun _ _ hx => image_eq_zero_of_notMem_tsupport
      (fun h => hx (tsupport_fderiv_apply_subset ℝ _ h))⟩
  have h₁ : ContDiffOn ℝ 1 (coord k v) Ω :=
    ((coord_smooth hv k).of_le (by simp)).contDiffOn
  have h₂ (j : Fin 3) : ContDiffOn ℝ 1 (coord i (coord j v)) Ω :=
    ((coord_smooth (coord_smooth hv j) i).of_le (by simp)).contDiffOn
  obtain ⟨-, -, ha⟩ := local_inner_ibp (μ := volume) (axis i) Ω.isOpen h₁ (h₂ k) (.inl hc)
  obtain ⟨-, hb, he⟩ := local_inner_ibp (μ := volume) (axis k) Ω.isOpen h₁ (h₂ i) (.inl hc)
  have heq (j l : Fin 3) : coord j (coord l v) = fun x => D₂ v x j l :=
    funext fun _ => H_apply hv.contDiffAt (axis j) (axis l)
  have hp : coord i (coord i (coord k v)) = coord k (coord i (coord i v)) := by
    funext x
    exact directional_perm (j := 3) isOpen_univ
      (hv.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 3)).contDiffOn (by simp)
      (((List.Perm.swap (axis k) (axis i) []).cons (axis i)).trans
        (List.Perm.swap (axis k) (axis i) [axis i])) (mem_univ x)
  change IntegrableOn (fun x => ⟪coord k (coord k v) x, coord i (coord i v) x⟫) Ω at hb
  change (∫ x in Ω, ⟪coord k v x, coord i (coord i (coord k v)) x⟫) =
    -(∫ x in Ω, ⟪coord i (coord k v) x, coord i (coord k v) x⟫) at ha
  change (∫ x in Ω, ⟪coord k v x, coord k (coord i (coord i v)) x⟫) =
    -(∫ x in Ω, ⟪coord k (coord k v) x, coord i (coord i v) x⟫) at he
  rw [hp, he, neg_inj] at ha
  simp only [heq, real_inner_self_eq_norm_sq] at hb ha
  exact ⟨hb, ha.symm⟩

/-- On one open set containing the compact support, the Hessian and
Laplacian have exactly the same L² size. Both mixed slots are counted. -/
theorem hessian_eq_laplacian (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v)
    (hs : tsupport v ⊆ Ω) :
    size Ω (D₂ v) = size Ω (fun x => ∑ i, D₂ v x i i) := by
  have hm : MemLp (D₂ v) 2 (volume.restrict (Ω : Set (Domain 3))) :=
    (D₂_continuous hv).memLp_of_hasCompactSupport (D₂_compact hk)
  have hl : MemLp (fun x => ∑ i, D₂ v x i i) 2 (volume.restrict (Ω : Set (Domain 3))) :=
    memLp_finsetSum _ fun i _ => (hm.eval_piLp i).eval_piLp i
  have hi (i k : Fin 3) := (mixed hv hk hs i k).1
  apply (sq_eq_sq₀ (size_nonneg _ _) (size_nonneg _ _)).mp
  rw [size_array _ hm, show size Ω (fun x => ∑ i, D₂ v x i i) ^ 2 = _ from size_square hl]
  simp only [← real_inner_self_eq_norm_sq, inner_sum, sum_inner]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => hi i k))]
  refine sum_congr rfl fun i _ => ?_
  rw [size_array _ (hm.eval_piLp i), integral_finsetSum _ (fun k _ => hi i k)]
  exact sum_congr rfl fun k _ =>
    (size_square ((hm.eval_piLp i).eval_piLp k)).trans (mixed hv hk hs i k).2

end Curvature.Harmonic.InteriorHessian
