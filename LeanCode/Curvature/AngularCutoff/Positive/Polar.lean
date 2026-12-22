import Curvature.Analysis.PositiveMatrix
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Positive matrices and polar factors

The first two assertions of `st:fm115-1:positive-matrices`. The positive root
of `J*J` is diagonal in an orthonormal eigenbasis and has the same lengths as
`J`, since `|Sv|² = ⟨J*Jv,v⟩ = |Jv|²`. This gives its eigenvalue bounds, the
isometry `Q = JS⁻¹` and the equality of the two operator distances.
-/

open ContinuousLinearMap Matrix Module Set
open scoped RealInnerProductSpace
noncomputable section

namespace Curvature.AngularCutoff.Positive

/-- Determinant and inverse bounds, including the empty matrix. -/
theorem matrix_bounds {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {a b : ℝ} (hA : A.IsSymm)
    (ha : 0 < a) (hab : a ≤ b) (h : ∀ z : EuclideanSpace ℝ (Fin d),
      a * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ A *ᵥ z.ofLp ∧ z.ofLp ⬝ᵥ A *ᵥ z.ofLp ≤ b * ‖z‖ ^ 2) :
    0 < A.det ∧ a ^ ((d : ℝ) / 2) ≤ √A.det ∧ √A.det ≤ b ^ ((d : ℝ) / 2) ∧
    ∀ z : EuclideanSpace ℝ (Fin d), b⁻¹ * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ A⁻¹ *ᵥ z.ofLp ∧
      z.ofLp ⬝ᵥ A⁻¹ *ᵥ z.ofLp ≤ a⁻¹ * ‖z‖ ^ 2 := by
  obtain ⟨-, hd, hi⟩ := positive_matrix_bounds hA ha hab h
  have hr {c : ℝ} (hc : 0 ≤ c) : c ^ ((d : ℝ) / 2) = √(c ^ d) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hc, mul_one_div]
  rw [hr ha.le, hr (ha.le.trans hab)]
  exact ⟨(pow_pos ha d).trans_le hd.1, Real.sqrt_le_sqrt hd.1, Real.sqrt_le_sqrt hd.2, hi⟩

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [FiniteDimensional ℝ E] in
/-- A positive operator is determined on each eigenspace of its square. -/
theorem root_eigenvector {S : E →L[ℝ] E} (hS : S.IsPositive) {m : ℝ} (hm : 0 ≤ m) {v : E}
    (h : S (S v) = (m * m) • v) : S v = m • v := by
  let w := S v - m • v
  have hw : S w = -(m • w) := by
    simp only [w, map_sub, map_smul, h, smul_sub, smul_smul]
    abel
  have hs := hS.inner_nonneg_left w
  rw [hw, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hs
  have hz : m * ‖w‖ ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
  rcases mul_eq_zero.mp hz with rfl | hz
  · have hn : ‖S v‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      refine (hS.isSymmetric (S v) v).symm.trans ?_
      change ⟪S (S v), v⟫ = 0
      rw [h, zero_mul, zero_smul, inner_zero_left]
    rw [zero_smul]
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hn)
  · exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hz))

/-- Existence and uniqueness of the positive square root of a positive
operator, with an orthonormal eigenbasis. -/
theorem root (T : E →L[ℝ] E) (hT : T.IsPositive) :
    ∃ S : E →L[ℝ] E, S.IsPositive ∧ (∀ v, S (S v) = T v) ∧
      (∀ R : E →L[ℝ] E, R.IsPositive → (∀ v, R (R v) = T v) → R = S) ∧
      ∃ (e : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (s : Fin (finrank ℝ E) → ℝ),
        (∀ i, 0 ≤ s i) ∧ ∀ i, S (e i) = s i • e i := by
  let e := hT.isSymmetric.eigenvectorBasis rfl
  let l := hT.isSymmetric.eigenvalues rfl
  have hl (i) : 0 ≤ l i := hT.toLinearMap.nonneg_eigenvalues rfl i
  have hTe (i) : T (e i) = l i • e i := hT.isSymmetric.apply_eigenvectorBasis rfl i
  let S : E →L[ℝ] E := LinearMap.toContinuousLinearMap
    (e.toBasis.constr ℝ fun i => √(l i) • e i)
  have hSe (i) : S (e i) = √(l i) • e i := by
    have h := e.toBasis.constr_basis ℝ (fun i => √(l i) • e i) i
    rwa [e.coe_toBasis] at h
  have hc (v : E) (i) : ⟪e i, S v⟫ = √(l i) * ⟪e i, v⟫ := by
    conv_lhs => rw [← e.sum_repr v]
    simp only [map_sum, map_smul, hSe, inner_sum, real_inner_smul_right, e.inner_eq_ite,
      e.repr_apply_apply]
    simp [mul_comm]
  have hS : S.IsPositive := by
    refine (isPositive_iff S).mpr ⟨fun v w => ?_, fun v => ?_⟩
    · change ⟪S v, w⟫ = ⟪v, S w⟫
      rw [← e.sum_inner_mul_inner (S v) w, ← e.sum_inner_mul_inner v (S w)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc, real_inner_comm, hc, real_inner_comm (e i) v]
      ring
    · rw [← e.sum_inner_mul_inner (S v) v]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [real_inner_comm, hc, mul_assoc]
      exact mul_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _)
  have hq (v) : S (S v) = T v := by
    refine DFunLike.congr_fun (f := S ∘L S) (g := T) (ContinuousLinearMap.coe_injective
      (e.toBasis.ext fun i => ?_)) v
    change S (S (e.toBasis i)) = T (e.toBasis i)
    rw [e.coe_toBasis, hSe, map_smul, hSe, smul_smul, Real.mul_self_sqrt (hl i), hTe]
  refine ⟨S, hS, hq, fun R hR hR' => ?_, e, fun i => √(l i), fun i => Real.sqrt_nonneg _, hSe⟩
  refine ContinuousLinearMap.coe_injective (e.toBasis.ext fun i => ?_)
  change R (e.toBasis i) = S (e.toBasis i)
  rw [e.coe_toBasis, hSe]
  exact root_eigenvector hR (Real.sqrt_nonneg _) (by rw [hR', hTe, Real.mul_self_sqrt (hl i)])

/-- The polar factor of a map with two-sided bounds. The operator `S` is the
positive square root of `J*J` and is unique. -/
theorem polar [FiniteDimensional ℝ F] (hd : finrank ℝ E = finrank ℝ F) (J : E →L[ℝ] F)
    {a b : ℝ} (ha : 0 < a) (h : ∀ v, a * ‖v‖ ≤ ‖J v‖ ∧ ‖J v‖ ≤ b * ‖v‖) :
    ∃ (S : E ≃L[ℝ] E) (Q : E ≃ₗᵢ[ℝ] F),
      (S : E →L[ℝ] E).IsPositive ∧ (∀ v, S (S v) = adjoint J (J v)) ∧
      (∀ R : E →L[ℝ] E, R.IsPositive → (∀ v, R (R v) = adjoint J (J v)) → R = S) ∧
      (∃ (e : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (s : Fin (finrank ℝ E) → ℝ),
        ∀ i, s i ∈ Icc a b ∧ S (e i) = s i • e i) ∧
      (∀ m : ℝ, End.HasEigenvalue (S : E →ₗ[ℝ] E) m → m ∈ Icc a b) ∧
      (∀ v, Q v = J (S.symm v)) ∧
      ‖J - (Q.toContinuousLinearEquiv : E →L[ℝ] F)‖ = ‖(S : E →L[ℝ] E) - 1‖ := by
  obtain ⟨S, hS, hq, hu, e, s, hs, he⟩ := root (adjoint J ∘L J) (isPositive_adjoint_comp_self J)
  have hn (v) : ‖S v‖ = ‖J v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    refine (hS.isSymmetric (S v) v).symm.trans ?_
    change ⟪S (S v), v⟫ = _
    rw [hq]
    exact adjoint_inner_left J v (J v)
  have hb {m : ℝ} {v : E} (hv : v ≠ 0) (hm : 0 ≤ m) (hv' : S v = m • v) : m ∈ Icc a b := by
    have hv₀ := norm_pos_iff.mpr hv
    have h' := h v
    rw [← hn, hv', norm_smul, Real.norm_of_nonneg hm] at h'
    exact ⟨le_of_mul_le_mul_right h'.1 hv₀, le_of_mul_le_mul_right h'.2 hv₀⟩
  have hi : Function.Injective S.toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have h' := (h v).1
    rw [← hn, show S v = 0 from hv, norm_zero] at h'
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h' ha) (norm_nonneg v))
  let S' : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo S.toLinearMap hi).toContinuousLinearEquiv
  have hS' (v) : S' v = S v := rfl
  have hSS : (S' : E →L[ℝ] E) = S := ContinuousLinearMap.ext hS'
  let L : E →ₗᵢ[ℝ] F := ⟨(J ∘L (S'.symm : E →L[ℝ] E)).toLinearMap, fun v => by
    change ‖J (S'.symm v)‖ = ‖v‖
    rw [← hn, ← hS', S'.apply_symm_apply]⟩
  let Q : E ≃ₗᵢ[ℝ] F := L.toLinearIsometryEquiv hd
  have hQ (v) : Q v = J (S'.symm v) := rfl
  refine ⟨S', Q, hSS ▸ hS, hq, fun R hR hR' => (hu R hR hR').trans hSS.symm,
    ⟨e, s, fun i => ⟨hb (e.toBasis.ne_zero i ∘ fun h => by rwa [e.coe_toBasis]) (hs i) (he i),
      he i⟩⟩, fun m hm => ?_, hQ, ?_⟩
  · obtain ⟨v, hv⟩ := hm.exists_hasEigenvector
    have hv' : S v = m • v := hv.apply_eq_smul
    have hp := hS.inner_nonneg_left v
    rw [hv', real_inner_smul_left, real_inner_self_eq_norm_sq] at hp
    exact hb hv.2 (nonneg_of_mul_nonneg_left hp (sq_pos_of_pos (norm_pos_iff.mpr hv.2))) hv'
  · have hf : J - (Q.toContinuousLinearEquiv : E →L[ℝ] F) =
        Q.toLinearIsometry.toContinuousLinearMap ∘L ((S' : E →L[ℝ] E) - 1) := by
      ext v
      change J v - Q v = Q (S' v - v)
      rw [map_sub, hQ (S' v), S'.symm_apply_apply]
    rw [hf, LinearIsometry.norm_toContinuousLinearMap_comp]

end Curvature.AngularCutoff.Positive
