import Curvature.Analysis.PositiveMatrix
import Curvature.Harmonic.Finish.Density
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Spectrum and density of a real metric matrix

Part 17, `st:xb-172:metric-spectrum`. Any orthonormal eigenbasis may
be used, including within a repeated eigenspace. The density matrix is
the divergence coefficient already used by the harmonic correction.
-/

open Matrix Set
open scoped Real RealInnerProductSpace Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.MetricSpectrum
open Harmonic.Finish (densityMatrix)

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Frame := OrthonormalBasis (Fin 3) ℝ V

variable {A g : Mat} {e : Frame} {l : Fin 3 → ℝ}

private theorem diagonalize (he : ∀ i, A *ᵥ (e i).ofLp = l i • (e i).ofLp) :
    ∃ U : Matrix.unitaryGroup (Fin 3) ℝ,
      A * (U : Mat) = (U : Mat) * diagonal l := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let U : Matrix.unitaryGroup (Fin 3) ℝ :=
    ⟨b.toBasis.toMatrix e.toBasis, b.toMatrix_orthonormalBasis_mem_unitary e⟩
  refine ⟨U, ?_⟩
  ext i j
  rw [Matrix.mul_diagonal, mul_comm]
  exact congrFun (he j) i

theorem determinant_norm (he : ∀ i, A *ᵥ (e i).ofLp = l i • (e i).ofLp) :
    A.det = (∏ i, l i) ∧ ‖A‖ = Finset.univ.sup' Finset.univ_nonempty (fun i => |l i|) := by
  obtain ⟨U,hU⟩ := diagonalize he
  constructor
  · have hd := congrArg Matrix.det hU
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm A.det] at hd
    exact mul_left_cancel₀ (Matrix.UnitaryGroup.det_isUnit U).ne_zero hd
  · have hn := congrArg norm hU
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal] at hn
    rw [hn]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonempty]
      intro i
      rw [Real.norm_eq_abs]
      exact Finset.le_sup' (fun j => |l j|) (Finset.mem_univ i)
    · exact Finset.sup'_le _ _ fun i _ => by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm l i

theorem quadratic_iff (he : ∀ i, A *ᵥ (e i).ofLp = l i • (e i).ofLp) (a b : ℝ) :
    (∀ v : V, a * ‖v‖^2 ≤ v.ofLp ⬝ᵥ A *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ A *ᵥ v.ofLp ≤ b * ‖v‖^2) ↔ ∀ i, l i ∈ Icc a b := by
  constructor
  · intro h i
    have H := h (e i)
    have h₀ : A.toEuclideanLin (e i) = l i • e i := by
      change WithLp.toLp 2 (A *ᵥ (e i).ofLp) = _
      rw [he]
      rfl
    rw [matrix_form_inner, h₀, real_inner_smul_right, real_inner_self_eq_norm_sq,
      e.norm_eq_one, one_pow, mul_one, mul_one, mul_one] at H
    exact H
  · intro h v
    have hn : ‖v‖^2 = ∑ i, ⟪e i,v⟫^2 := by
      simpa only [Real.norm_eq_abs,sq_abs] using (e.sum_sq_norm_inner_right v).symm
    rw [matrix_eigen_sum _ e l he, hn, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i).1 (sq_nonneg _),
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i).2 (sq_nonneg _)⟩

theorem symmetric (hs : A.IsSymm) :
    let h := isHermitian_iff_isSymm.mpr hs
    let l := h.eigenvalues
    let e := h.eigenvectorBasis
    (∀ i, A *ᵥ (e i).ofLp = l i • (e i).ofLp) ∧ A.det = (∏ i, l i) ∧
    ‖A‖ = Finset.univ.sup' Finset.univ_nonempty (fun i => |l i|) ∧
    ∀ a b : ℝ, (∀ v : V, a * ‖v‖^2 ≤ v.ofLp ⬝ᵥ A *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ A *ᵥ v.ofLp ≤ b * ‖v‖^2) ↔ ∀ i, l i ∈ Icc a b := by
  intro h l e
  have he := h.mulVec_eigenvectorBasis
  exact ⟨he,(determinant_norm he).1,(determinant_norm he).2,quadratic_iff he⟩

theorem density (hg : g.PosDef) :
    let ρ := √g.det
    let G := densityMatrix g
    0 < ρ ∧ G.IsSymm ∧ G.PosDef ∧ G.det = ρ ∧ g = G.det • G⁻¹ := by
  intro ρ G
  have hp : 0 < ρ := Real.sqrt_pos.mpr hg.det_pos
  have hG : G.PosDef := hg.inv.smul hp
  have hd : G.det = ρ := by
    rw [show G = ρ • g⁻¹ from rfl, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv, pow_succ, mul_right_comm,
      show ρ^2 = g.det from Real.sq_sqrt hg.det_pos.le, mul_inv_cancel₀ hg.det_pos.ne', one_mul]
  have hi : G * g = ρ • (1 : Mat) := by
    rw [show G = ρ • g⁻¹ from rfl, smul_mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne')]
  refine ⟨hp, isHermitian_iff_isSymm.mp hG.isHermitian, hG, hd, ?_⟩
  calc
    g = G⁻¹ * (G * g) := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'),
        Matrix.one_mul]
    _ = _ := by rw [hi, mul_smul_comm, Matrix.mul_one, hd]

/-- Recover each metric eigenvalue on the same vector, with no relabelling
of the other two density eigenvalues. -/
theorem complementary (hg : g.PosDef)
    (he : ∀ i, densityMatrix g *ᵥ (e i).ofLp = l i • (e i).ofLp) (i : Fin 3) :
    g *ᵥ (e i).ofLp = (∏ j ∈ Finset.univ.erase i, l j) • (e i).ofLp := by
  let G := densityMatrix g
  have hG : G.PosDef := (density hg).2.2.1
  have hd : G.det = ∏ j, l j := (determinant_norm he).1
  have hi : l i ≠ 0 := Finset.prod_ne_zero_iff.mp
    (show (∏ j, l j) ≠ 0 from hd.symm.trans_ne hG.det_pos.ne') i (Finset.mem_univ i)
  have h : l i • (G⁻¹ *ᵥ (e i).ofLp) = (e i).ofLp := by
    rw [← Matrix.mulVec_smul, ← he, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'), Matrix.one_mulVec]
  have hx : G⁻¹ *ᵥ (e i).ofLp = (l i)⁻¹ • (e i).ofLp :=
    (inv_smul_smul₀ hi _).symm.trans (congrArg ((l i)⁻¹ • ·) h)
  calc
    g *ᵥ (e i).ofLp = (G.det • G⁻¹) *ᵥ (e i).ofLp :=
      congrArg (fun M : Mat => M *ᵥ (e i).ofLp) (density hg).2.2.2.2
    _ = _ := by
      rw [Matrix.smul_mulVec, hx, smul_smul, hd,
        ← Finset.prod_erase_mul _ l (Finset.mem_univ i), mul_assoc,
        mul_inv_cancel₀ hi, mul_one]

/-- A common frame chosen from the density matrix, with one index for
each occurrence of an eigenvalue. -/
theorem density_spectrum (hg : g.PosDef) :
    let G := densityMatrix g
    let hG : G.PosDef := (density hg).2.2.1
    let e := hG.isHermitian.eigenvectorBasis
    let ν := hG.isHermitian.eigenvalues
    ∀ i, 0 < ν i ∧ G *ᵥ (e i).ofLp = ν i • (e i).ofLp ∧
      g *ᵥ (e i).ofLp = (∏ j ∈ Finset.univ.erase i, ν j) • (e i).ofLp := by
  intro G hG e ν i
  exact ⟨hG.eigenvalues_pos i, hG.isHermitian.mulVec_eigenvectorBasis i,
    complementary hg hG.isHermitian.mulVec_eigenvectorBasis i⟩

end Curvature.MetricSpectrum
