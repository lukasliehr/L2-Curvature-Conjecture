import Curvature.Einstein.ConeSpeed.Ellipsoid

/-!
# Sharp speed in a given spatial direction

The support of the translated velocity ellipsoid is attained by
one of two explicit null vectors. The estimate applies on the whole
closed ellipsoid. Squaring the resulting speed inequality gives the
scalar coefficient needed by the first-order energy form.

See `st:einstein-b:cone-speed`.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.ConeSpeed

def directional (z : Sym 4) (ω : SpatialVector) : ℝ :=
  |b z ⬝ᵥ ω.ofLp| / a z + Real.sqrt (directionForm z ω / a z)

variable {z : Sym 4} {u ω : SpatialVector} {v : ℝ}

theorem directional_pos (hz : z ∈ admissible) (hω : ‖ω‖ = 1) : 0 < directional z ω :=
  add_pos_of_nonneg_of_pos (div_nonneg (abs_nonneg _) (a_pos hz).le)
    (Real.sqrt_pos.mpr (div_pos (direction_pos hz hω) (a_pos hz)))

theorem projection_le (hz : z ∈ admissible) (hω : ‖ω‖ = 1) (hu : velocityForm z u ≤ 0) :
    |ω.ofLp ⬝ᵥ u.ofLp| ≤ directional z ω := by
  let x := u.ofLp + shift z
  have ha := a_pos hz
  have hQ := direction_pos hz hω
  have hx : x ⬝ᵥ (S z)⁻¹ *ᵥ x ≤ (a z)⁻¹ := by
    rw [ellipsoid hz] at hu
    unfold x
    linarith only [hu]
  have he : |ω.ofLp ⬝ᵥ x| ≤ Real.sqrt (directionForm z ω / a z) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs,div_eq_mul_inv]
    exact (dual_estimate (S_pos hz) x ω.ofLp hQ).trans (mul_le_mul_of_nonneg_left hx hQ.le)
  have he' : ω.ofLp ⬝ᵥ u.ofLp = ω.ofLp ⬝ᵥ x - b z ⬝ᵥ ω.ofLp / a z := by
    rw [show x = u.ofLp + shift z from rfl,shift,dotProduct_add,dotProduct_smul,
      dotProduct_comm ω.ofLp (b z),smul_eq_mul,div_eq_inv_mul,add_sub_cancel_right]
  rw [he',directional,add_comm]
  exact (abs_sub _ _).trans (add_le_add he (by rw [abs_div,abs_of_pos ha]))

theorem dual_unit (hω : ‖ω‖ = 1) (u : SpatialVector) : |ω.ofLp ⬝ᵥ u.ofLp| ≤ ‖u‖ := by
  rw [← Symmetric.inner_eq_dot]
  exact (abs_real_inner_le_norm ω u).trans_eq (by rw [hω,one_mul])

/-- Both signs of the extremal displacement lie on the null surface. -/
theorem extremum (hz : z ∈ admissible) (hω : ‖ω‖ = 1) {ε : ℝ} (hε : ε^2 = 1) :
    ∃ u : SpatialVector, velocityForm z u = 0 ∧ ω.ofLp ⬝ᵥ u.ofLp =
      ε * Real.sqrt (directionForm z ω / a z) - b z ⬝ᵥ ω.ofLp / a z := by
  let Q := directionForm z ω
  let r := ε * Real.sqrt (Q / a z) / Q
  let x := r • (S z *ᵥ ω.ofLp)
  have hQ : 0 < Q := direction_pos hz hω
  have ha := a_pos hz
  have hr : r ^ 2 * Q = (a z)⁻¹ := by
    rw [show r = ε * Real.sqrt (Q / a z) / Q from rfl,div_pow,mul_pow,hε,
      Real.sq_sqrt (div_pos hQ ha).le]
    field_simp
  have hx : x ⬝ᵥ (S z)⁻¹ *ᵥ x = (a z)⁻¹ := by
    rw [show x = r • (S z *ᵥ ω.ofLp) from rfl,mulVec_smul,mulVec_mulVec,
      (S z).nonsing_inv_mul ((S z).isUnit_iff_isUnit_det.mp (S_pos hz).isUnit),one_mulVec,
      dotProduct_smul,smul_dotProduct,dotProduct_comm _ ω.ofLp,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,← sq]
    exact hr
  let u : SpatialVector := WithLp.toLp 2 (x - shift z)
  refine ⟨u,?_,?_⟩
  · rw [ellipsoid hz]
    change -(a z)⁻¹ + (x - shift z + shift z) ⬝ᵥ (S z)⁻¹ *ᵥ (x - shift z + shift z) = 0
    rw [sub_add_cancel,hx,neg_add_cancel]
  · change ω.ofLp ⬝ᵥ (x - shift z) = _
    rw [dotProduct_sub,show x = r • (S z *ᵥ ω.ofLp) from rfl,dotProduct_smul,shift,
      dotProduct_smul,dotProduct_comm ω.ofLp (b z),smul_eq_mul,smul_eq_mul,div_eq_inv_mul (b z ⬝ᵥ _)]
    exact congrArg (· - (a z)⁻¹ * (b z ⬝ᵥ ω.ofLp))
      (div_mul_cancel₀ (ε * Real.sqrt (Q / a z)) hQ.ne')

theorem attained (hz : z ∈ admissible) (hω : ‖ω‖ = 1) :
    ∃ u : SpatialVector, velocityForm z u = 0 ∧ |ω.ofLp ⬝ᵥ u.ofLp| = directional z ω := by
  have ha := a_pos hz
  rcases le_total 0 (b z ⬝ᵥ ω.ofLp) with hh|hh
  · obtain ⟨u,hu,he⟩ := extremum hz hω (ε := -1) (by norm_num)
    refine ⟨u,hu,?_⟩
    rw [he,directional,abs_of_nonneg hh,neg_one_mul,abs_of_nonpos (by
      exact sub_nonpos.mpr ((neg_nonpos.mpr (Real.sqrt_nonneg _)).trans (div_nonneg hh ha.le)))]
    ring
  · obtain ⟨u,hu,he⟩ := extremum hz hω (ε := 1) (by norm_num)
    refine ⟨u,hu,?_⟩
    rw [he,directional,abs_of_nonpos hh,one_mul,abs_of_nonneg
      (sub_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg hh ha.le).trans (Real.sqrt_nonneg _)))]
    ring

theorem directional_le (hz : z ∈ admissible) (hω : ‖ω‖ = 1)
    (hv : ∀ u, velocityForm z u = 0 → ‖u‖ ≤ v) : directional z ω ≤ v := by
  obtain ⟨u,hu,he⟩ := attained hz hω
  exact he.symm.trans_le ((dual_unit hω u).trans (hv u hu))

theorem discriminant (hz : z ∈ admissible) (hv : directional z ω ≤ v) :
    a z * v^2 - 2 * |b z ⬝ᵥ ω.ofLp| * v - ω.ofLp ⬝ᵥ c z *ᵥ ω.ofLp ≥ 0 := by
  have ha := a_pos hz
  rw [directional,add_comm,← le_sub_iff_add_le] at hv
  have h₀ := (Real.sqrt_le_iff.mp hv).2
  rw [direction_eq] at h₀
  field_simp at h₀
  apply le_of_mul_le_mul_left _ ha
  nlinarith only [h₀,sq_abs (b z ⬝ᵥ ω.ofLp)]

end Curvature.Einstein.ConeSpeed
