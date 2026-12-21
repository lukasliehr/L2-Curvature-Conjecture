import Curvature.Weighted.Elliptic.Low.Uniform
import Curvature.Weighted.Elliptic.XEmbedding
import Curvature.Weighted.Elliptic.SourceSpace

/-!
# Jacobi spaces at weaker weights

`st:a3-jacobi:weaker`. The two closed graph spaces have the exact
sum norms. The inclusions preserve representatives. The continuous
and continuously differentiable representatives below are measured
in every end and core chart, on the full chart target.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
namespace AtlasData
variable [MeasurableSpace M] [BorelSpace M] (A : AtlasData hg) {δ : ℝ}

theorem classical_uniform (hd : δ ∈ Ico (-1/2:ℝ) 0) {u : M → ℝ} (hu : A.MemX δ u) :
    ∃! v : M → ℝ, ContMDiff I 𝓘(ℝ,ℝ) 1 v ∧ v =ᵐ[A.μ] u ∧
      A.cOneSize v ≤ A.classicalBudget A.Λ hd * A.xNorm δ u := by
  obtain ⟨z,hz,he,hc⟩ := (A.classical_pieces hd).choose_spec.2 hu
  have ha : ContMDiff I 𝓘(ℝ,ℝ) 1 (A.assemble z) :=
    contMDiff_finsetSum (fun q _ => A.pull_smooth q (hz q) (he q))
  have hu' := A.assemble_ae hg he
  refine ⟨A.assemble z,⟨ha,hu',?_⟩,fun v hv =>
    CoreAtlas.continuous_unique hv.1.continuous ha.continuous (hv.2.1.trans hu'.symm)⟩
  obtain ⟨v,⟨hv,he',hh,_⟩,_⟩ := (A.low_uniform hd hu.1).2
  have heq : v = A.assemble z :=
    CoreAtlas.continuous_unique hv ha.continuous (he'.trans hu'.symm)
  rw [heq] at hh
  have hb : A.height δ (A.assemble z) ≤ A.lowBudget A.Λ hd * A.scalarNorm 2 δ u :=
    (le_self_add.trans le_self_add).trans hh
  rw [CoreAtlas.classicalBudget,add_mul,Finset.sum_mul]
  refine add_le_add (iSup_le fun p => ?_) (iSup_le fun i => iSup_le fun x => iSup_le fun hx => ?_)
  · have h₀ : 1 ≤ ENNReal.ofReal (A.w p ^ (-δ)) :=
      ENNReal.one_le_ofReal.mpr (Real.one_le_rpow (A.w_one p) (neg_nonneg.mpr hd.2.le))
    exact (le_mul_of_one_le_left zero_le h₀).trans
      ((le_iSup (fun y => ENNReal.ofReal (A.w y ^ (-δ)) * ‖A.assemble z y‖ₑ) p).trans
        (hb.trans (mul_le_mul_right le_self_add _)))
  · refine (A.derivative_sum hz he hc i hx).trans_eq ?_
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem classical_bound (hd : δ ∈ Ico (-1/2:ℝ) 0) : ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ {u}, A.MemX δ u → ∃! v : M → ℝ, ContMDiff I 𝓘(ℝ,ℝ) 1 v ∧
      v =ᵐ[A.μ] u ∧ A.cOneSize v ≤ C * A.xNorm δ u :=
  ⟨A.classicalBudget A.Λ hd,A.classicalBudget_finite A.Λ hd,fun {_} => A.classical_uniform hd⟩

set_option synthInstance.maxHeartbeats 80000 in
/-- Uniform estimates on the actual real classes. Both embeddings
hold for every fixed atlas, independently of the potential. -/
theorem weaker (hd : δ ∈ Ico (-1/2:ℝ) 0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      (∀ u : A.Space 2 δ, ∃ v, Continuous v ∧ v =ᵐ[A.μ] A.repr u ∧
        A.height δ v + eLpNorm (Green.covectorLength g (A.differential (A.repr u))) 3 A.μ +
          eLpNorm (Green.covectorLength g (A.differential (A.repr u))) 4 A.μ ≤ C * ‖u‖ₑ ∧
        A.Vanishes v) ∧
      ∀ u : A.XSpace δ, ∃ v, ContMDiff I 𝓘(ℝ,ℝ) 1 v ∧ v =ᵐ[A.μ] A.reprX u ∧
        A.cOneSize v ≤ C * ‖u‖ₑ := by
  refine ⟨A.lowBudget A.Λ hd + A.classicalBudget A.Λ hd,ENNReal.add_lt_top.mpr
    ⟨A.lowBudget_finite A.Λ hd,A.classicalBudget_finite A.Λ hd⟩,fun u => ?_,fun u => ?_⟩
  · obtain ⟨v,⟨hv,he,hn,ht⟩,_⟩ := (A.low_uniform hd (A.mem_repr le_rfl u)).2
    refine ⟨v,hv,he,?_,ht⟩
    rw [A.norm_eq u]
    exact (add_le_add (add_le_add le_rfl le_self_add) le_self_add).trans
      (hn.trans (mul_le_mul_left le_self_add _))
  · obtain ⟨v,⟨hv,he,hn⟩,_⟩ := A.classical_uniform hd (A.memX_repr u)
    exact ⟨v,hv,he,hn.trans (by rw [A.xNorm_eq u]; exact mul_le_mul_left le_add_self _)⟩

end AtlasData
end Curvature.Weighted.Elliptic
