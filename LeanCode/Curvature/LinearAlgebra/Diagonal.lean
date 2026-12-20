import Curvature.Geometry.Observer
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Signed diagonal bases of real forms

Lemma 10.4 (`st:xb-010:diagonal-form`). No norm or scalar product on the
underlying vector space is assumed. The form may have a radical. Negative
and positive counts are computed by intrinsic maximal dimensions.
-/

open Module Set

noncomputable section

namespace Curvature

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

omit [DecidableEq ι] in
private theorem diagonal_from_isometry (B : LinearMap.BilinForm ℝ E)
    (hs : ∀ u v, B u v = B v u) (w : ι → ℝ)
    (L : E ≃ₗ[ℝ] (ι → ℝ))
    (hL : ∀ u, B u u = ∑ i, w i * (L u i * L u i)) (v z : E) :
    B v z = ∑ i, w i * (L v i * L z i) := by
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  calc
    _ = B (v + z) (v + z) - B v v - B z z := by
      simp only [map_add, LinearMap.add_apply, hs z v]
      ring
    _ = _ := by
      rw [hL, hL, hL, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_add, Pi.add_apply]
      ring

/-- **Lemma 10.4** (`st:xb-010:diagonal-form`), including dimension zero. -/
theorem diagonal_form [FiniteDimensional ℝ E] (B : LinearMap.BilinForm ℝ E)
    (hs : ∀ u v, B u v = B v u) (hd : finrank ℝ E = d) :
    ∃ (b : Basis (Fin d) ℝ E) (w : Fin d → ℝ),
      (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧
      ∀ i j, B (b i) (b j) = if i = j then w i else 0 := by
  subst d
  obtain ⟨w, hw, ⟨e⟩⟩ :=
    QuadraticForm.equivalent_one_zero_neg_one_weighted_sum_squared B.toQuadraticMap
  let L := e.toLinearEquiv
  have he (v : E) : B v v = ∑ i, w i * (L v i * L v i) := by
    have h := (e.map_app v).symm
    rw [QuadraticMap.weightedSumSquares_apply] at h
    exact h
  refine ⟨(Pi.basisFun ℝ _).map L.symm, w, hw, fun i j => ?_⟩
  rw [diagonal_from_isometry B hs w L he]
  simp [Pi.basisFun_apply, Pi.single_apply, mul_ite]
  by_cases h : i = j <;> simp [h, Ne.symm]

variable {B : LinearMap.BilinForm ℝ E} {b : Basis ι ℝ E} {w : ι → ℝ}

/-- Converse in arbitrary coordinates. The weights may also be
unnormalized eigenvalues. -/
theorem diagonal_equiv (hb : ∀ i j, B (b i) (b j) = if i = j then w i else 0) :
    QuadraticMap.Equivalent B.toQuadraticMap (QuadraticMap.weightedSumSquares ℝ w) := by
  refine ⟨⟨b.equivFun, fun v => ?_⟩⟩
  change QuadraticMap.weightedSumSquares ℝ w (b.equivFun v) = B v v
  rw [QuadraticMap.weightedSumSquares_apply]
  have hv : (∑ i, b.equivFun v i • b i) = v := b.sum_repr v
  conv_rhs => rw [← hv]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hb,
    mul_ite, mul_zero, Fintype.sum_ite_eq']
  exact Finset.sum_congr rfl fun i _ => by ring

/-- In particular, any two diagonalizations have the same negative count. -/
theorem diagonal_signature (hb : ∀ i j, B (b i) (b j) = if i = j then w i else 0) :
    sigNeg B.toQuadraticMap = {i | w i < 0}.ncard ∧
    sigPos B.toQuadraticMap = {i | 0 < w i}.ncard :=
  ⟨QuadraticForm.sigNeg_of_equiv_weightedSumSquares (diagonal_equiv hb),
    QuadraticForm.sigPos_of_equiv_weightedSumSquares (diagonal_equiv hb)⟩

omit [Fintype ι] in
theorem diagonal_weight_ne_zero (hb : ∀ i j, B (b i) (b j) = if i = j then w i else 0)
    (hn : B.Nondegenerate) (i : ι) : w i ≠ 0 := by
  intro hi
  have he : B (b i) = 0 := b.ext fun j => by simp [hb, hi]
  exact b.ne_zero i (hn.1 _ (fun z => by rw [he]; rfl))

omit [Fintype ι] in
theorem diagonal_weight_one (hb : ∀ i j, B (b i) (b j) = if i = j then w i else 0)
    (hw : ∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) (hp : ∀ v, v ≠ 0 → 0 < B v v)
    (i : ι) : w i = 1 := by
  have h := hp (b i) (b.ne_zero i)
  rw [hb, if_pos rfl] at h
  rcases hw i with h' | h' | h' <;> linarith

theorem exists_signed_frame [FiniteDimensional ℝ E] (hs : ∀ u v, B u v = B v u)
    (hn : B.Nondegenerate) (hd : finrank ℝ E = d) :
    ∃ (b : Basis (Fin d) ℝ E) (w : Fin d → ℝ),
      (∀ i, w i * w i = 1) ∧ ∀ i j, B (b i) (b j) = if i = j then w i else 0 := by
  obtain ⟨b, w, hw, hb⟩ := diagonal_form B hs hd
  refine ⟨b, w, fun i => ?_, hb⟩
  rcases hw i with h | h | h
  · rw [h]; norm_num
  · exact (diagonal_weight_ne_zero hb hn i h).elim
  · rw [h, one_mul]

theorem exists_ortho_frame [FiniteDimensional ℝ E] (hs : ∀ u v, B u v = B v u)
    (hp : ∀ v, v ≠ 0 → 0 < B v v) (hd : finrank ℝ E = d) :
    ∃ b : Basis (Fin d) ℝ E, Observer.OrthoFrame B b := by
  obtain ⟨b, w, hw, hb⟩ := diagonal_form B hs hd
  exact ⟨b, fun i j => by rw [hb, diagonal_weight_one hb hw hp]⟩

theorem exists_lorentz_frame [FiniteDimensional ℝ E] (hs : ∀ u v, B u v = B v u)
    (hn : B.Nondegenerate) (hneg : sigNeg B.toQuadraticMap = 1)
    (hd : finrank ℝ E = d) :
    ∃ (b : Basis (Fin d) ℝ E) (t : Fin d), Observer.LorentzFrame B b t := by
  obtain ⟨b, w, hw, hb⟩ := diagonal_form B hs hd
  rw [(diagonal_signature hb).1] at hneg
  obtain ⟨t, ht⟩ := Set.ncard_eq_one.mp hneg
  have hsigned (i : Fin d) : w i = if i = t then -1 else 1 := by
    have hi : w i < 0 ↔ i = t := by
      change i ∈ {j | w j < 0} ↔ i = t
      rw [ht, Set.mem_singleton_iff]
    simp only [← hi]
    rcases hw i with h | h | h
    · norm_num [h]
    · exact (diagonal_weight_ne_zero hb hn i h).elim
    · norm_num [h]
  exact ⟨b, t, fun i j => by rw [hb, hsigned i]⟩

end Curvature
