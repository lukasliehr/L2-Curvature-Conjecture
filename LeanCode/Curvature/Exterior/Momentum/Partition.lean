import Curvature.Calculus.Principal
import Curvature.Optical.JetProducts

/-!
# Splitting the differentiated ray equation

For `st:fd094-2:higher-momentum`, the single block contains the
unknown top derivative. All the other partitions have strictly
lower inner orders, with no such terms at order one.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Momentum

open Calculus (properPartitions chainTerm chain_split partSize_lt chainTerm_bound)
open Optical.JetProducts (jet term)
open Graph.JetBound (finite)

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {j m : ℕ} {K D : ℝ} {f : F → G} {Z : E → F} {w : E}

theorem opNorm_le {A : E [×j]→L[ℝ] F} (hK : 0 ≤ K)
    (h : ∀ u : Fin j → E, (∀ i, ‖u i‖ ≤ 1) → ‖A u‖ ≤ K) : ‖A‖ ≤ K := by
  refine ContinuousMultilinearMap.opNorm_le_bound hK fun v => ?_
  let u := fun i => ‖v i‖⁻¹ • v i
  have hu (i : Fin j) : ‖u i‖ ≤ 1 := by
    by_cases hz : v i = 0
    · simp [u,hz]
    · unfold u
      rw [norm_smul,Real.norm_of_nonneg
        (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have he : (fun i => ‖v i‖ • u i) = v := by
    funext i
    by_cases hz : v i = 0
    · simp [hz]
    · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) _
  have hh := A.map_smul_univ (fun i => ‖v i‖) u
  rw [he] at hh
  rw [hh,norm_smul,Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right (h u hu) (by positivity)

def remainder (j : ℕ) (D K : ℝ) := (properPartitions j).card * D * K^j

theorem remainder_nonneg (j : ℕ) (hD : 0 ≤ D) (hK : 0 ≤ K) :
    0 ≤ remainder j D K := by unfold remainder; positivity

theorem remainder_one (D K : ℝ) : remainder 1 D K = 0 := by
  have he : properPartitions 1 = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    have h := (Calculus.mem_properPartitions p).mp hp
    exact (by decide : ¬2 ≤ 1) (h.trans p.length_le)
  simp [remainder,he]

theorem split_bound (hj : 0 < j) (hm : j ≤ m) (hf : ContDiffAt ℝ ∞ f (Z w))
    (hZ : ContDiffAt ℝ ∞ Z w) (hK : 1 ≤ K) (hD : jet m f (Z w) ≤ D)
    (hlower : ∀ k, 0 < k → k < j → ‖iteratedFDeriv ℝ k Z w‖ ≤ K)
    {u : Fin j → E} (hu : ∀ i, ‖u i‖ ≤ 1) :
    ‖iteratedFDeriv ℝ j (f ∘ Z) w u‖ ≤
      ‖fderiv ℝ f (Z w) (iteratedFDeriv ℝ j Z w u)‖ + remainder j D K := by
  have hd := Optical.JetProducts.nonneg.trans hD
  have hr (p : OrderedFinpartition j) (hp : p ∈ properPartitions j) :
      ‖chainTerm f Z w p‖ ≤ D * K^j := by
    refine (chainTerm_bound p).trans (mul_le_mul ((term (p.length_le.trans hm)).trans hD)
      ?_ (by positivity) hd)
    calc
      _ ≤ ∏ _i : Fin p.length, K :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          fun i _ => hlower _ (p.partSize_pos i) (partSize_lt hp i)
      _ ≤ _ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_pow_right₀ hK p.length_le
  have hb : ‖∑ p ∈ properPartitions j, chainTerm f Z w p‖ ≤ remainder j D K :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum hr).trans_eq (by
      rw [Finset.sum_const,nsmul_eq_mul,remainder,mul_assoc]))
  rw [chain_split hj (hf.of_le (finite j)) (hZ.of_le (finite j)),_root_.add_apply]
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    ((ContinuousMultilinearMap.unit_le_opNorm _ ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hu)).trans hb))

end Curvature.Exterior.Momentum
