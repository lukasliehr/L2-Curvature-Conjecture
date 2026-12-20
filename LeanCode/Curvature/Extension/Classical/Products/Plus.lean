import Curvature.Extension.Classical.Products
import Curvature.Extension.Classical.Residual.Size

/-!
# The stronger source norm

For Lemma 42.5, `st:classical-extension:map`, an element of `Z` may
have infinite enhanced size. Algebraic estimates hold before finiteness
is established, including multiplication by the zero scalar.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

def plus (u : Z E) : ℝ≥0∞ := zPlusNorm u.repr

theorem Space.repr_measurable {s : ℕ} {ι : Type} [Fintype ι] {L : Layout s ι} {ν : ℝ}
    (u : Space L E ν) : AEStronglyMeasurable u.repr volume := by
  rw [← vol_top]
  exact u.mem.1.localL2.aestronglyMeasurable

theorem plus_finite_iff (u : Z E) : plus u < ⊤ ↔ MemZPlus u.repr :=
  ⟨fun h => ⟨u.repr_measurable, h⟩, fun h => h.2⟩

theorem plus_le_of_ae {u : Z E} {v : Z F} {c : ℝ}
    (h : ∀ᵐ x ∂volume, ‖u.repr x‖ ≤ c * ‖v.repr x‖) :
    plus u ≤ ENNReal.ofReal c * plus v := by
  unfold plus zPlusNorm
  rw [mul_add]
  refine add_le_add (eLpNorm_le_mul_eLpNorm_of_ae_le_mul h _) ?_
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
  filter_upwards [h] with x hx
  rw [norm_smul, norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

theorem plus_map (L : E →L[ℝ] F) (u : Z E) :
    plus (mapField (orderedLayout 0) (-5/2) L u) ≤ ENNReal.ofReal ‖L‖ * plus u := by
  apply plus_le_of_ae
  have he := mapField_repr L u
  filter_upwards [he.filter_mono (ae_mono (show (volume : Measure X) ≤ vol ⊤ by rw [vol_top]))]
    with x hx
  rw [hx]
  exact L.le_opNorm _

theorem plus_smul (c : ℝ) (u : Z E) :
    plus (c • u) ≤ ENNReal.ofReal |c| * plus u := by
  apply plus_le_of_ae
  have he := Space.repr_smul c u
  filter_upwards [he.filter_mono (ae_mono (show (volume : Measure X) ≤ vol ⊤ by rw [vol_top]))]
    with x hx
  rw [hx, Pi.smul_apply, norm_smul, Real.norm_eq_abs]

theorem plus_add (u v : Z E) : plus (u + v) ≤ plus u + plus v := by
  let w (a : Z E) := fun x => p x ^ (3 / 2 : ℝ) • a.repr x
  have hm (a : Z E) : AEStronglyMeasurable (w a) volume :=
    (p_continuous.rpow_const (p := 3 / 2) (fun x => Or.inl (p_pos x).ne')).aestronglyMeasurable.smul
      a.repr_measurable
  have he := (Space.repr_add u v).filter_mono
    (ae_mono (show (volume : Measure X) ≤ vol ⊤ by rw [vol_top]))
  have hw : w (u + v) =ᵐ[volume] w u + w v := by
    filter_upwards [he] with x hx
    simp only [w, hx, Pi.add_apply, smul_add]
  unfold plus zPlusNorm
  rw [add_add_add_comm]
  exact add_le_add ((eLpNorm_congr_ae he).trans_le
    (eLpNorm_add_le u.repr_measurable v.repr_measurable le_rfl))
    ((eLpNorm_congr_ae hw).trans_le (eLpNorm_add_le (hm u) (hm v) (by norm_num)))

theorem plus_zero : plus (0 : Z E) = 0 := by
  apply le_zero_iff.mp
  simpa using plus_smul 0 (0 : Z E)

theorem plus_neg (u : Z E) : plus (-u) ≤ plus u := by
  simpa using plus_smul (-1) u

theorem plus_sub (u v : Z E) : plus (u - v) ≤ plus u + plus v := by
  rw [sub_eq_add_neg]
  exact (plus_add _ _).trans (add_le_add le_rfl (plus_neg _))

theorem plus_sum {ι : Type*} (S : Finset ι) (u : ι → Z E) :
    plus (∑ i ∈ S, u i) ≤ ∑ i ∈ S, plus (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [plus_zero]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (plus_add _ _).trans (add_le_add le_rfl ih)

theorem mulAPlus_bound [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (B : E →L[ℝ] F →L[ℝ] G) (u : A E) (v : Z F) :
    plus (mulAZ B u v) ≤ ENNReal.ofReal (‖B‖ * Residual.supConstant * ‖u‖) * plus v := by
  apply plus_le_of_ae
  filter_upwards [mulAZ_repr B u v, u.representative_ae] with x he hu
  rw [he, ← hu, mul_assoc ‖B‖ Residual.supConstant]
  exact (B.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Residual.A_sup u x) (norm_nonneg B)) (norm_nonneg _))

/-- The order-zero graph has precisely its single slot. -/
theorem norm_ordered_zero {ν : ℝ} (u : Ordered E 0 ν) :
    ENNReal.ofReal ‖u‖ = eLpNorm (fun x => multiplier ν 0 x • u.repr x) 2 volume := by
  have hall (σ τ : Word 0) : σ = τ := by
    obtain ⟨i, a⟩ := σ
    obtain ⟨j, c⟩ := τ
    have hij : i = j := by omega
    subst j
    refine congrArg (Sigma.mk i) (funext fun k => ?_)
    have := k.isLt
    have := i.isLt
    omega
  have he (σ : Word 0) := hall σ (sortedWord (zeroIndex 0))
  rw [Ordered.norm_eq, orderedNorm, orderedSq, Finset.sum_eq_single (sortedWord (zeroIndex 0))]
  · rw [toIndex_sortedWord, zeroIndex_val, termNorm, one_div, ← ENNReal.rpow_two,
      ENNReal.rpow_rpow_inv two_ne_zero, vol_top]
    unfold term
    rw [derivative_zero]
  · exact fun a _ ha => (ha (he a)).elim
  · simp

theorem norm_le_plus (u : Z E) : ENNReal.ofReal ‖u‖ ≤ plus u := by
  rw [norm_ordered_zero]
  refine le_trans ?_ (le_add_self : _ ≤ plus u)
  apply eLpNorm_mono
  intro x
  rw [multiplier_Z, norm_smul, norm_smul, Real.norm_of_nonneg (p_pos _).le,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos (p_pos _) _).le]
  exact mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le
    (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num)) (norm_nonneg _)

end Curvature.Extension.Classical
