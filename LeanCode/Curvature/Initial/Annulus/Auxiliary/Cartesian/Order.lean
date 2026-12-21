import Curvature.Initial.Annulus.Auxiliary.Cartesian.Term

/-!
# Summing the Cartesian terms at one order

For Lemma 46.3(4) (`st:initial-defects:aux`), the derivative in
the smooth Cartesian sum is the same representative as in the
unweighted Sobolev norm, almost everywhere.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary.Cartesian

open Parabolic.Graph (Field Ambient)
open Weighted (JetIndex degree unweightedNorm)
open Extension.Classical (Sym Matrix3 classicalPartial sumNorm)
open Extension.Classical.Interior.Holder (asMatrix)

variable {a δ : ℝ} {u : Field} {v : Ambient → Sym} {m : ℕ}

theorem classical_bound (hu : ContDiff ℝ ∞ u) (m : ℕ) :
    unweightedNorm ⊤ m u ≤
      ∑ α : JetIndex m, eLpNorm (classicalPartial α.val u) 2 volume := by
  apply Weighted.le_of_sq_eNorm
  rw [Weighted.unweightedNorm_sq,Weighted.unweightedSq,Weighted.vol_top,sq,Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  have hd := Weighted.derivative_classical (Ω := ⊤)
    (hu.contDiffOn.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m))
    (Weighted.mem_indices.mp α.property)
  rw [Weighted.vol_top,Mixed.derivs_axis] at hd
  rw [eLpNorm_congr_ae hd,sq]
  exact mul_le_mul_right (Finset.single_le_sum (f := fun β : JetIndex m =>
    eLpNorm (classicalPartial β.val u) 2 volume) (fun _ _ => zero_le) (Finset.mem_univ α)) _

theorem order (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (ha : 0 ≤ a)
    (hm : m ≤ 3) (hδ : δ ≤ -1/2)
    (hs : EqOn u (asMatrix ∘ v) {x | ‖x‖ < 3/4})
    (ho : EqOn u (fun _ => 0) {x | 1 < ‖x‖})
    (hb : cNorm shell 3 u ≤ ENNReal.ofReal a) :
    unweightedNorm ⊤ m u ≤
      2 * sumNorm ⊤ m δ v + ENNReal.ofReal (Fintype.card (JetIndex m) * (a * volumeCost)) := by
  refine (classical_bound hu m).trans ?_
  rw [← Atoms.weightedSum_eq hv,Atoms.weightedSum,Finset.mul_sum,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,← nsmul_eq_mul,
    ← Finset.card_univ,← Finset.sum_const,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  have ht : -1 ≤ -δ - 3/2 + (degree α.val : ℝ) :=
    by linarith [Nat.cast_nonneg (α := ℝ) (degree α.val)]
  have he := term hv ha ht hs ho hb
    ⟨α.val,Weighted.mem_indices.mpr ((Weighted.mem_indices.mp α.property).trans hm)⟩
  rw [ENNReal.ofReal_ofNat] at he
  exact he

end Curvature.Initial.Annulus.Auxiliary.Cartesian
