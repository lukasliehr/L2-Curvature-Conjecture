import Curvature.Weighted.Products
import Curvature.Weighted.Conventions
import Curvature.Sobolev.WeightedEmbedding
import Curvature.Extension.Classical.Boundary.Seed.Interpolation

/-!
# Unweighted multi-indices and ordered derivatives

For `st:fd029-1:euclidean-norms`, specialize the ordered comparison to
the constant base one. The order-j array has its own sharp upper
multiplicity j!, independent of the dimension of the fibre.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Weighted

open Extension.Classical.Boundary (unweighted_mono)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Region} {s m : ℕ} {f : X → E}

theorem LocalSobolev.lower_order (hf : LocalSobolev Ω m f) (h : s ≤ m) :
    LocalSobolev Ω s f :=
  ⟨hf.localL2,fun α => hf.exists_deriv ⟨α.val,mem_indices.mpr ((mem_indices.mp α.property).trans h)⟩⟩

theorem MemSobolev.lower_order (hf : MemSobolev Ω m f) (h : s ≤ m) :
    MemSobolev Ω s f :=
  ⟨hf.1.lower_order h,(unweighted_mono _ _ h).trans_lt hf.2⟩

theorem partial_le_unweightedNorm (Ω : Region) (f : X → E) {α : Index} (h : degree α ≤ m) :
    eLpNorm (derivative Ω α f) 2 (vol Ω) ≤ unweightedNorm Ω m f := by
  apply le_of_sq_eNorm
  rw [unweightedNorm_sq,unweightedSq]
  have hh := Finset.single_le_sum (f := fun a : JetIndex m =>
    eLpNorm (derivative Ω a.val f) 2 (vol Ω) ^ 2) (fun _ _ => zero_le)
      (Finset.mem_univ (⟨α,mem_indices.mpr h⟩ : JetIndex m))
  exact hh

theorem value_le_unweightedNorm (Ω : Region) (m : ℕ) (f : X → E) :
    eLpNorm f 2 (vol Ω) ≤ unweightedNorm Ω m f := by
  simpa only [derivative_zero] using
    partial_le_unweightedNorm Ω f (show degree 0 ≤ m by simp)

theorem MemSobolev.memLp_two (hf : MemSobolev Ω m f) : MemLp f 2 (vol Ω) :=
  ⟨hf.1.localL2.aestronglyMeasurable,(value_le_unweightedNorm Ω m f).trans_lt hf.2⟩

theorem LocalSobolev.ordered_bound [CompleteSpace E] (hf : LocalSobolev Ω m f) {j : ℕ}
    (hj : j ≤ m) :
    eLpNorm (ordered Ω j f) 2 (vol Ω) ≤
      ENNReal.ofReal (Real.sqrt j.factorial) * unweightedNorm Ω m f := by
  have he : normAt (fun _ => 1) Ω j 0 f = unweightedNorm Ω j f := by
    unfold normAt unweightedNorm unweightedSq
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    change eLpNorm (fun x => (1:ℝ) ^ exponent 0 α.val • derivative Ω α.val f x) 2 (vol Ω) ^ 2 = _
    simp
  have h := (ordered_comparison (hf.lower_order hj) 0 (b := fun _ => 1) measurable_const).2
  rw [he] at h
  refine le_trans ?_ (h.trans (mul_le_mul_right (unweighted_mono _ _ hj) _))
  apply le_of_sq_eNorm
  rw [orderedAt,one_div,← ENNReal.rpow_two (x := _ ^ (_:ℝ)), ENNReal.rpow_inv_rpow two_ne_zero]
  simp only [Real.one_rpow,one_smul]
  have hh := Finset.single_le_sum (f := fun i : Fin (j+1) => eLpNorm (ordered Ω i.val f) 2 (vol Ω) ^ 2)
    (fun _ _ => zero_le) (Finset.mem_univ (Fin.last j))
  exact hh

theorem LocalSobolev.ordered_one_bound [CompleteSpace E] (hf : LocalSobolev ⊤ m f)
    (hm : 1 ≤ m) :
    eLpNorm (ordered ⊤ 1 f) 2 volume ≤ unweightedNorm ⊤ m f := by
  simpa [vol_top] using hf.ordered_bound hm

end Curvature.Weighted
