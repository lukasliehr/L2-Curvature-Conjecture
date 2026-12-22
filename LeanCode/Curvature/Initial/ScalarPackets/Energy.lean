import Curvature.Initial.ScalarPackets.Basic
import Curvature.Sobolev.IntegerOrder

/-!
# Energy of angular pieces

Lemma `st:scalar-assembly:counting` (i).
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D)

theorem Partition.sum_cut_sq_le {ι : Type*} [Fintype ι] {ν : ι → Sphere} {r : ℝ}
    (P : Partition ν r) (f : D) : ∑ i, ‖(P.cut i f).val‖^2 ≤ ‖f.val‖^2 := by
  have hi (g : D) : Integrable (fun ξ => ‖g.val ξ‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp g.val).1).mp (Lp.memLp g.val)
  simp_rw [Sobolev.l2_norm_sq]
  rw [← integral_finsetSum _ (fun i _ => hi (P.cut i f))]
  refine integral_mono_ae (integrable_finsetSum _ (fun i _ => hi (P.cut i f))) (hi f) ?_
  filter_upwards [ae_all_iff.mpr (fun i => P.cut_ae i f),Measure.ae_ne volume (0:Space)]
    with ξ he hz
  calc
    _ ≤ ∑ i, P.weight i (Differentiate.unit ξ) * ‖f.val ξ‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [he i,angular,if_neg hz,norm_smul,Real.norm_of_nonneg (P.nonneg _ _),mul_pow]
      exact mul_le_mul_of_nonneg_right
        (by rw [sq]; exact mul_le_of_le_one_left (P.nonneg _ _) (P.range _ _).2) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul,P.unity,one_mul]

namespace Partitions
variable (P : Partitions)

theorem coarse_sq_le (f : D) : ∑ s, ‖(P.coarse s f).val‖^2 ≤ ‖f.val‖^2 :=
  P.alpha.sum_cut_sq_le f

theorem piece_sq_le (h : Width) (f : D) : ∑ i, ‖(P.piece h i f).val‖^2 ≤ ‖f.val‖^2 := by
  rw [Fintype.sum_prod_type]
  exact (Finset.sum_le_sum (fun s _ => (P.fine h).eta.sum_cut_sq_le (P.coarse s f))).trans
    (P.coarse_sq_le f)

end Partitions
end Curvature.Initial.ScalarAssembly
