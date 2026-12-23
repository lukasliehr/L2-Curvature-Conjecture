import Curvature.Connection.Entries.Boosts
import Curvature.LowReference.LowEstimates
import Curvature.Recovery.CapProducts.Factors
import Curvature.Recovery.Remainder.Entries

/-!
# The supremum of the second fundamental form

For Theorem `st:a20-reference-budgets:main`. An entry `k_ij` is up to its sign the entry
`(A_i)^0_j` of the connection. The scalar Sobolev inequalities on a leaf, applied to this entry and
to its three frame derivatives, bound its supremum by `C_S² (‖dA‖₂ + 3 ‖d²A‖₂)`. Both norms are
terms of `N_1`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery.Budgets

open CapProducts (capFrame entries entry_norms leaf_word_bounds)
open Connection (Setting)
open DivCurl (arrayNorm)
open Harmonic (X volumeMeasure)
open LeafHessian (length_continuous second_continuous)
open LowReference (LowEstimates whole)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S : ℝ} {P : FramedProduct C 0 S 2} {B : Cartan.Potential I M}
  {Φ : FaceFamily I g t} {c η : ℝ}

/-- One summand is at most the whole sum in `[0,∞]`. -/
local macro "summand" : tactic => `(tactic| repeat first
  | with_reducible exact le_rfl
  | with_reducible_and_instances exact le_add_self
  | refine le_trans ?_ le_self_add)

/-- The entries `k_ij = -(A_i)^0_j` of the second form -/
theorem second_entry (p : M) (a : Fin 3 × Fin 3) :
    secondField C p a = -spatialField C p (a.1,0,a.2.succ) := by
  have h : spatialField C p (a.1,0,a.2.succ) = -secondField C p a := (C.spatial_boost a.1 a.2 p).1
  rw [h,neg_neg]

/-- The norm `‖k‖_∞` on every leaf, including both caps, is at most `36 C_S² N_1` for the scalar
constant `C_S` of the low estimates. -/
theorem second_top (h : LowEstimates P B Φ c η) (hN : P.slab.sizeN (whole P) B 1 < ⊤) (s : P.J) :
    P.slab.leaves.slice ⊤ (secondField C) s ≤
      ENNReal.ofReal (36 * c ^ 2) * P.slab.sizeN (whole P) B 1 := by
  have hc : 0 ≤ c := zero_le_one.trans h.one_le
  have hA : SmoothArray I (spatialField C) := fun a => C.smooth_A a.1.succ a.2.1 a.2.2
  have h₀ : P.slab.leaves.slice 2 (jet C 0 (spatialField C)) s < ⊤ := by
    have h₁ : P.slab.leaves.slice 2 (spatialField C) s ≤ ENNReal.ofReal (c * η) :=
      (P.slab.leaves.slice_le_meet (ps := [2,3,6]) (by simp) s).trans
        (le_trans (by summand) (h.product.leaf s))
    refine lt_of_eq_of_lt ?_ (h₁.trans_lt ENNReal.ofReal_lt_top)
    simp only [Leaves.slice,jet_zero]
  have hj (i : ℕ) (hi : i ≤ 1) : P.slab.leaves.slice 2 (jet C (i + 1) (spatialField C)) s ≤
      P.slab.sizeN (whole P) B 1 := by
    refine le_trans ?_ (P.slab.slice_le_sizeN (K := whole P) (B := B) hi ⟨s.val,s.property⟩)
    refine le_trans ?_ (le_self_add.trans (le_self_add.trans le_self_add))
    exact le_add_self
  have key (a : Fin 3 × Fin 3) :
      eLpNorm (fun x => secondField C (P.leaf s x) a) ⊤ (P.slab.leaves.measure s) ≤
        ENNReal.ofReal (c ^ 2) * (P.slab.sizeN (whole P) B 1 +
          3 * P.slab.sizeN (whole P) B 1) := by
    have hz : (fun x => spatialField C (P.leaf s x) (a.1,0,a.2.succ)) ∈
        entries 𝓘(ℝ,X) (capFrame P s) 0 fun x => spatialField C (P.leaf s x) :=
      ⟨(Fin.elim0,(a.1,0,a.2.succ)),rfl⟩
    obtain ⟨hs,k₀,k₁,k₂⟩ := entry_norms hA hz
    have hm : MemLp (fun x => spatialField C (P.leaf s x) (a.1,0,a.2.succ)) 2
        (volumeMeasure (C.spatial (P.slab.level s))) :=
      ⟨hs.continuous.aestronglyMeasurable,(k₀ 2).trans_lt h₀⟩
    have hd := (k₁ 2).trans (hj 0 zero_le_one)
    have hd₂ := (k₂ 2).trans (hj 1 le_rfl)
    have hb := (leaf_word_bounds (h.leaf s).cap hc hs ⟨2,by norm_num,by norm_num,hm⟩
      ⟨(length_continuous (C.spatial (P.slab.level s)) hs).aestronglyMeasurable,
        hd.trans_lt hN⟩).2.2
      ⟨(second_continuous _ (C.spatial (P.slab.level s)) hs).aestronglyMeasurable,
        hd₂.trans_lt hN⟩
    have he : eLpNorm (fun x => secondField C (P.leaf s x) a) ⊤ (P.slab.leaves.measure s) =
        eLpNorm (fun x => spatialField C (P.leaf s x) (a.1,0,a.2.succ)) ⊤
          (P.slab.leaves.measure s) := by
      rw [← eLpNorm_neg]
      exact congrArg (eLpNorm · ⊤ _) (funext fun x => by
        rw [Pi.neg_apply,second_entry,neg_neg])
    rw [he]
    exact hb.trans (mul_le_mul_right (add_le_add hd (mul_le_mul_right hd₂ _)) _)
  refine ((array_entry_bounds fun a => ?_).2.1 le_top).trans
    ((Finset.sum_le_sum fun a _ => key a).trans_eq ?_)
  · exact ((continuous_apply a).comp ((secondField_smooth C).continuous.comp
      (P.slab.level s).smooth.continuous)).aestronglyMeasurable
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
      ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
    push_cast
    ring

end Curvature.Recovery.Budgets
