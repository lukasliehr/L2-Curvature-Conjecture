import Curvature.Calculus.MatrixBounds

/-!
# Order reversal for inverse metric matrices

Part 20, `st:fm205-1:metric-matrices`. Completing the square at
the two inverse images of a covector proves the order reversal
without choosing eigenvectors.
-/

open Filter Matrix Set
open scoped Matrix.Norms.Frobenius Real Topology
noncomputable section

namespace Curvature.Restart.MetricMatrices
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ} {g h : Mat n} {b : ℝ}

def q (g : Mat n) (x : Fin n → ℝ) := x ⬝ᵥ g *ᵥ x

def Between (b : ℝ) (g h : Mat n) : Prop :=
  ∀ x, b⁻¹ * q g x ≤ q h x ∧ q h x ≤ b * q g x

theorem q_smul (b : ℝ) (g : Mat n) (x : Fin n → ℝ) : q (b • g) x = b * q g x := by
  rw [q,q,smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem q_nonneg (hg : g.PosDef) (x : Fin n → ℝ) : 0 ≤ q g x := by
  simpa only [star_trivial,q] using hg.posSemidef.dotProduct_mulVec_nonneg x

theorem inverse_le (hg : g.PosDef) (hh : h.PosDef) (hle : ∀ x, q g x ≤ q h x)
    (x : Fin n → ℝ) : q h⁻¹ x ≤ q g⁻¹ x := by
  let u := g⁻¹ *ᵥ x
  let v := h⁻¹ *ᵥ x
  have hu : g *ᵥ u = x := by
    unfold u
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),
      one_mulVec]
  have hv : h *ᵥ v = x := by
    unfold v
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh.det_pos.ne'),
      one_mulVec]
  have he : u ⬝ᵥ g *ᵥ v = v ⬝ᵥ x := by
    have H := dotProduct_transpose_mulVec g u v
    rwa [(isHermitian_iff_isSymm.mp hg.isHermitian).eq,hu] at H
  have h₁ := q_nonneg hg (u-v)
  rw [q,mulVec_sub,hu,sub_dotProduct,dotProduct_sub,dotProduct_sub,he] at h₁
  have h₂ := hle v
  rw [q,q,hv] at h₂
  change x ⬝ᵥ v ≤ x ⬝ᵥ u
  rw [dotProduct_comm x v,dotProduct_comm x u]
  linarith only [h₁,h₂]

theorem smul_inverse (hg : g.PosDef) (hb : 0 < b) : (b • g)⁻¹ = b⁻¹ • g⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [smul_mul_assoc,mul_smul_comm,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),
    inv_smul_smul₀ hb.ne']

theorem inverse (hg : g.PosDef) (hh : h.PosDef) (hb : 1 ≤ b) (hcomp : Between b g h) :
    Between b g⁻¹ h⁻¹ := by
  have hp := zero_lt_one.trans_le hb
  intro x
  have hl := inverse_le hh (hg.smul hp) (fun y => (q_smul b g y).symm ▸ (hcomp y).2) x
  have hu := inverse_le (hg.smul (inv_pos.mpr hp)) hh
    (fun y => (q_smul b⁻¹ g y).symm ▸ (hcomp y).1) x
  rw [smul_inverse hg hp,q_smul] at hl
  rw [smul_inverse hg (inv_pos.mpr hp),inv_inv,q_smul] at hu
  exact ⟨hl,hu⟩

theorem cotangent (hg : g.PosDef) (hh : h.PosDef) (hb : 1 ≤ b) (hcomp : Between b g h)
    (x : Fin n → ℝ) :
    (√b)⁻¹ * √(q g⁻¹ x) ≤ √(q h⁻¹ x) ∧ √(q h⁻¹ x) ≤ √b * √(q g⁻¹ x) := by
  have hp := zero_lt_one.trans_le hb
  obtain ⟨hl,hu⟩ := inverse hg hh hb hcomp x
  rw [← Real.sqrt_inv,← Real.sqrt_mul (inv_pos.mpr hp).le,← Real.sqrt_mul hp.le]
  exact ⟨Real.sqrt_le_sqrt hl,Real.sqrt_le_sqrt hu⟩

theorem log_det {A : ℝ → Mat n} {D : Mat n} {t : ℝ} (ha : HasDerivAt A D t) (ht : (A t).PosDef) :
    HasDerivAt (fun s => Real.log (A s).det) ((A t)⁻¹ * D).trace t := by
  simpa only [Real.log_abs] using (hasDerivAt_log_abs_det ha ht.det_pos.ne').2

end Curvature.Restart.MetricMatrices
