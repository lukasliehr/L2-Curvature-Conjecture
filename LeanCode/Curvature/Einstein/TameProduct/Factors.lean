import Curvature.Einstein.EuclideanNorms
import Curvature.Einstein.EndClass
import Curvature.Einstein.WeakJets
import Curvature.Extension.Classical.Boundary.Seed.Words

/-!
# Norms of individual jet factors

For `st:fd029-1:tame-product`, a differential in L² costs just its
own order. L³ and L⁶ cost one additional derivative, the supremum two.
A norm-one slot projection does not enlarge any multi-index norm.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Einstein.Tame

open Weighted (X JetIndex MemSobolev derivative unweightedNorm degree vol euclideanConstant)
open Sobolev (directional coordinateDirections)
open Extension.Classical.Boundary (unweighted_partial unweighted_mono)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ} {f : X → E}

def factor (β : Weighted.Index) (f : X → E) (x : X) :=
  ‖directional (coordinateDirections β) f x‖

theorem factor_continuous (hf : ContDiff ℝ ∞ f) (β : Weighted.Index) :
    Continuous (factor β f) := (Sobolev.directional_contDiff hf _).continuous.norm

variable [FiniteDimensional ℝ E]

theorem projected_norm [FiniteDimensional ℝ F] (hf : MemSobolev ⊤ m f)
    (L : E →L[ℝ] F) (hl : ‖L‖ ≤ 1) :
    unweightedNorm ⊤ m (L ∘ f) ≤ unweightedNorm ⊤ m f := by
  letI := FiniteDimensional.complete ℝ E
  letI := FiniteDimensional.complete ℝ F
  apply Weighted.le_of_sq_eNorm
  rw [Weighted.unweightedNorm_sq,Weighted.unweightedNorm_sq,Weighted.unweightedSq,
    Weighted.unweightedSq]
  refine Finset.sum_le_sum fun α _ => pow_le_pow_left₀ (zero_le) ?_ 2
  rw [eLpNorm_congr_ae (hf.1.derivative_linear L α)]
  exact eLpNorm_mono fun x =>
    (L.le_of_opNorm_le hl (derivative ⊤ α.val f x)).trans_eq (one_mul _)

theorem projection_norm {ι : Type*} [Fintype ι] (A : ι → Type*)
    [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℝ (A i)] (i : ι) :
    ‖PiLp.proj (𝕜 := ℝ) 2 A i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
    (PiLp.norm_apply_le x i).trans_eq (one_mul _).symm

theorem factor_two (hs : ContDiff ℝ ∞ f) {β : Weighted.Index} (hb : degree β ≤ m) :
    eLpNorm (factor β f) 2 volume ≤ euclideanConstant * unweightedNorm ⊤ m f := by
  letI := FiniteDimensional.complete ℝ E
  have he := Weighted.derivative_unique
    (Sobolev.classical_weak ((hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)).contDiffOn
      (s := (⊤ : Weighted.Region))) β hb).1
  unfold factor
  rw [eLpNorm_norm,← Weighted.vol_top,← eLpNorm_congr_ae he]
  exact (Weighted.partial_le_unweightedNorm _ _ hb).trans
    ((one_mul _).symm.le.trans (mul_le_mul_left Weighted.one_le_euclideanConstant _))

private theorem shifted (hs : ContDiff ℝ ∞ f) (hf : MemSobolev ⊤ m f)
    {k : ℕ} {β : Weighted.Index} (hb : k + degree β ≤ m) :
    MemSobolev ⊤ k (directional (coordinateDirections β) f) ∧
    unweightedNorm ⊤ k (directional (coordinateDirections β) f) ≤ unweightedNorm ⊤ m f := by
  letI := FiniteDimensional.complete ℝ E
  have hl := (unweighted_partial hs k (β := β) rfl).trans (unweighted_mono _ _ hb)
  have hc := (Sobolev.directional_contDiff hs (coordinateDirections β)).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
  exact ⟨⟨Weighted.classical_localSobolev hc.contDiffOn,hl.trans_lt hf.2⟩,hl⟩

theorem factor_three_six (hs : ContDiff ℝ ∞ f) (hf : MemSobolev ⊤ m f)
    {β : Weighted.Index} (hb : 1 + degree β ≤ m) :
    eLpNorm (factor β f) 3 volume ≤ euclideanConstant * unweightedNorm ⊤ m f ∧
    eLpNorm (factor β f) 6 volume ≤ euclideanConstant * unweightedNorm ⊤ m f := by
  obtain ⟨hw,hl⟩ := shifted hs hf hb
  obtain ⟨h6,h3⟩ := hw.six_three
  unfold factor
  rw [eLpNorm_norm,eLpNorm_norm]
  exact ⟨h3.trans (mul_le_mul_right hl _),h6.trans (mul_le_mul_right hl _)⟩

theorem factor_sup (hs : ContDiff ℝ ∞ f) (hf : MemSobolev ⊤ m f)
    {β : Weighted.Index} (hb : 2 + degree β ≤ m) :
    eLpNorm (factor β f) ∞ volume ≤ euclideanConstant * unweightedNorm ⊤ m f := by
  obtain ⟨hw,hl⟩ := shifted hs hf hb
  unfold factor
  rw [eLpNorm_norm]
  exact hw.sup_bound.trans (mul_le_mul_right hl _)

end Curvature.Einstein.Tame
