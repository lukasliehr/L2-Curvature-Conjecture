import Curvature.Weighted.Elliptic.Conjugation.Expansion

/-!
# Multiplication at a shifted weight

`st:weighted-elliptic-b:conjugation` (1). The bound is chosen on
the underlying atlas, before any choice of Riemannian metric. It is
valid for any input weight and each order through two.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
open Mixed (derivs subindices mem_subindices binomial)
open Sobolev (axis)

namespace CoreAtlas
variable (A : CoreAtlas M) {s : ℕ} {p δ γ : ℝ} (P : Profile p)
    {α β : Weighted.Index} {u : M → ℝ}

def slotCoefficient (q : A.Index) (s : ℕ) (α : JetIndex s) : ℝ≥0∞ :=
  Sum.elim (fun _ => 1) (fun _ => (Sobolev.coefficient s α.val : ℝ≥0∞)) q

theorem scalarNorm_slots (s : ℕ) (δ : ℝ) (u : M → ℝ) :
    A.scalarNorm s δ u ^ 2 = ∑ q, ∑ a : JetIndex s, A.slotCoefficient q s a *
      eLpNorm (A.slot q δ a.val u) 2 volume ^ 2 := by
  rw [scalarNorm,A.partitionNorm_sq,partitionSq]
  refine Finset.sum_congr rfl fun q _ => ?_
  cases q with
  | inl i =>
    simp only [pieceSq,Sum.elim_inl,slot_end,slotCoefficient,one_mul,normSq,vol_top]
  | inr j =>
    simp only [pieceSq,Sum.elim_inr,slot_core,slotCoefficient,coreSq]

def profileCost (s : ℕ) := (∑ q, ∑ a : JetIndex s,
  A.slotCoefficient q s a * (4 * A.maxCoeff P q) ^ 2) ^ (1/2:ℝ)

theorem profileCost_finite (s : ℕ) : A.profileCost P s < ⊤ := by
  rw [profileCost,ENNReal.rpow_lt_top_iff_of_pos (by norm_num)]
  refine ENNReal.sum_lt_top.mpr fun q _ => ENNReal.sum_lt_top.mpr fun a _ =>
    ENNReal.mul_lt_top ?_ (ENNReal.pow_lt_top (ENNReal.mul_lt_top
      (by finiteness) (A.maxCoeff_finite P q)))
  cases q <;> simp [slotCoefficient]

theorem profile_bound (hs : s ≤ 2) (hγ : γ = δ + p) (hu : LocalScalar s u) :
    A.scalarNorm s γ (A.factorFn P * u) ≤ A.profileCost P s * A.scalarNorm s δ u := by
  apply le_of_sq_eNorm
  rw [A.scalarNorm_slots,mul_pow,profileCost,one_div,← ENNReal.rpow_two,
    ENNReal.rpow_inv_rpow two_ne_zero,Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  have h := A.slot_estimate P hu q hs (mem_indices.mp a.property) hγ
  rw [← mul_assoc] at h
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_right (pow_le_pow_left₀ zero_le h _) _

theorem profile_mem (hs : s ≤ 2) (hγ : γ = δ + p) (hu : A.MemScalar s δ u) :
    A.MemScalar s γ (A.factorFn P * u) :=
  ⟨A.local_mul P hu.1,(A.profile_bound P hs hγ hu.1).trans_lt
    (ENNReal.mul_lt_top (A.profileCost_finite P s) hu.2)⟩

end CoreAtlas
end Curvature.Weighted.Elliptic
