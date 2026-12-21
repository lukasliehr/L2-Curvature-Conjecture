import Curvature.Bel.BoundaryAlgebra.Null

/-!
# Boundary densities in the transverse orientation

Lemma 19.23 (`st:bel:boundary`), algebra for (a) and (b).
The signed formula uses the induced Riemannian volume on a spacelike
face and a normalized transversal on a null face.
-/

open Module Set
noncomputable section

namespace Curvature.Bel.BoundaryAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V ≃ₗ[ℝ] Dual ℝ V)

theorem weight_spacelike (N : V) (Y : Spatial → V) (hn : L N N = -1)
    (hy : ∀ i, L N (Y i) = 0)
    (hdet : 0 ≤ (Matrix.of fun i j => L (Y i) (Y j)).det) :
    weight L N Y = Real.sqrt (Matrix.of fun i j => L (Y i) (Y j)).det := by
  let u : Slot → V := Fin.cons N Y
  let G := Matrix.of fun i j => L (u i) (u j)
  have he : G.det = -(Matrix.of fun i j => L (Y i) (Y j)).det := by
    rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
    have h₀ : G 0 0 = -1 := hn
    have hz (i : Spatial) : G 0 i.succ = 0 := hy i
    have hm : G.submatrix Fin.succ Fin.succ = Matrix.of fun i j => L (Y i) (Y j) := by
      ext i j
      simp only [G,u,Matrix.submatrix_apply,Matrix.of_apply,Fin.cons_succ]
    simp [h₀,hz,hm]
  change Real.sqrt |G.det| = _
  rw [he,abs_neg,abs_of_nonneg hdet]

/-- Transversality provides a representative even when the normal is null. -/
theorem normalize_pairing (X W : V) (hx : L W X ≠ 0) : L W (-(L W X)⁻¹ • X) = -1 := by
  rw [map_smul,smul_eq_mul,neg_mul,inv_mul_cancel₀ hx]

theorem transverse_independent (X W : V) (Y : Spatial → V)
    (ht : Submodule.span ℝ (range Y) = LinearMap.ker (L W))
    (hi : LinearIndependent ℝ Y) (hx : L W X ≠ 0) : LinearIndependent ℝ (Fin.cons X Y) :=
  hi.finCons (by rw [ht,LinearMap.mem_ker]; exact hx)

variable [FiniteDimensional ℝ V]

theorem signed_spacelike (o : Orientation ℝ V Slot) (hd : finrank ℝ V = 4)
    (X J N : V) (Y : Spatial → V)
    (ht : Submodule.span ℝ (range Y) = LinearMap.ker (L N))
    (hn : L N N = -1) (hs : ∀ a b, L a b = L b a)
    (hdet : 0 ≤ (Matrix.of fun i j => L (Y i) (Y j)).det) :
    let d := Real.sqrt (Matrix.of fun i j => L (Y i) (Y j)).det
    (L N X < 0 → signedDensity L o X J Y = -L J N * d) ∧
    (0 < L N X → signedDensity L o X J Y = L J N * d) := by
  have hy (i : Spatial) : L N (Y i) = 0 := by
    rw [← LinearMap.mem_ker,← ht]
    exact Submodule.subset_span (mem_range_self i)
  have h := signed_density L o hd X J N N Y ht hn hs
  rw [weight_spacelike L N Y hn hy hdet] at h
  exact h

theorem normalized_rescale (hd : finrank ℝ V = 4)
    (W X : V) (Y : Spatial → V) {c : ℝ} (hc : 0 < c) (hx : L W X = -1) :
    L (c • W) (c⁻¹ • X) = -1 ∧ weight L (c⁻¹ • X) Y = c⁻¹ * weight L X Y := by
  constructor
  · rw [map_smul L,LinearMap.smul_apply,map_smul,smul_smul,mul_inv_cancel₀ hc.ne',one_smul,hx]
  · rw [weight_smul L hd,abs_of_pos (inv_pos.mpr hc)]

end Curvature.Bel.BoundaryAlgebra
