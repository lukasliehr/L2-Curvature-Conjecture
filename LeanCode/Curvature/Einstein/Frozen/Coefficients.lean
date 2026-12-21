import Curvature.Einstein.Frozen.Basic

/-!
# Scalar formulas for the frozen coefficients

In the scalar state the first slot is u, the second is ∂ₜu and the
last three are its spatial gradient. The formulas give symmetry,
positivity, and smoothness on the admissible coefficient region.

See `st:einstein-a:frozen-system`.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Frozen
open Wave (Eucl)

def coords (u v : ℝ) (x : Vec 3) : Vec 5 := Fin.cons u (prepend v x)

theorem coords_surjective (y : Vec 5) : ∃ u v x, y = coords u v x := by
  refine ⟨y 0,Fin.tail y 0,Fin.tail (Fin.tail y),?_⟩
  rw [coords,prepend_eta,Fin.cons_self_tail]

theorem coords_dot (u v a b : ℝ) (x y : Vec 3) :
    coords u v x ⬝ᵥ coords a b y = u*a + (v*b + x ⬝ᵥ y) := by
  rw [dotProduct,Fin.sum_univ_succ]
  rfl

theorem bordered_mulVec (s : ℝ) (b : Vec 4) (D : Mat 4) (a : ℝ) (y : Vec 4) :
    bordered s b D *ᵥ Fin.cons a y = Fin.cons (s*a + b ⬝ᵥ y) (D *ᵥ y) := by
  funext i
  rw [mulVec,dotProduct,Fin.sum_univ_succ]
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change 0*a + (D *ᵥ y) i = (D *ᵥ y) i
    rw [zero_mul,zero_add]

theorem bordered_symm (s : ℝ) {D : Mat 4} (hD : D.IsSymm) : (bordered s 0 D).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  cases i using Fin.cases with
  | zero => cases j using Fin.cases <;> rfl
  | succ i =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact hD.apply i j

theorem scalarA₀_symm {z : Mat 4} (hz : z.IsSymm) : (scalarA₀ z).IsSymm := by
  apply bordered_symm
  rw [Matrix.IsSymm,block_transpose,(spatial_symm hz.inv).eq]

theorem scalarA_symm (z : Mat 4) (j : Fin 3) : (scalarA z j).IsSymm := by
  apply bordered_symm
  rw [Matrix.IsSymm,block_transpose,transpose_zero]

theorem A₀_selfAdjoint (q : ℕ) {z : Mat 4} (hz : z.IsSymm) : IsSelfAdjoint (A₀ q z) :=
  tensor_selfAdjoint q (scalarA₀_symm hz)

theorem A_selfAdjoint (q : ℕ) (z : Mat 4) (j : Fin 3) : IsSelfAdjoint (A q z j) :=
  tensor_selfAdjoint q (scalarA_symm z j)

theorem scalarA₀_mulVec (z : Mat 4) (u v : ℝ) (x : Vec 3) :
    scalarA₀ z *ᵥ coords u v x =
      coords u (-(z⁻¹ 0 0) * v) (spatial z⁻¹ *ᵥ x) := by
  rw [scalarA₀,coords,bordered_mulVec,block_mulVec]
  simp [coords]

theorem scalarA_mulVec (z : Mat 4) (j : Fin 3) (u v : ℝ) (x : Vec 3) :
    scalarA z j *ᵥ coords u v x =
      coords 0 (-2 * row z⁻¹ j * v - (spatial z⁻¹ *ᵥ x) j) (-v • spatial z⁻¹ j) := by
  rw [scalarA,coords,bordered_mulVec,block_mulVec]
  simp [coords,neg_dotProduct,sub_eq_add_neg,Matrix.mulVec]

theorem scalarB_mulVec (u v : ℝ) (x : Vec 3) :
    scalarB *ᵥ coords u v x = coords (-v) 0 0 := by
  rw [scalarB,coords,bordered_mulVec,prepend_dot]
  simp [coords]
  funext i; fin_cases i <;> rfl

theorem scalarA₀_form (z : Mat 4) (u v : ℝ) (x : Vec 3) :
    coords u v x ⬝ᵥ scalarA₀ z *ᵥ coords u v x =
      u^2 + (-(z⁻¹ 0 0)) * v^2 + x ⬝ᵥ spatial z⁻¹ *ᵥ x := by
  rw [scalarA₀_mulVec,coords_dot]
  ring

theorem scalarA_form (z : Mat 4) (j : Fin 3) (u v : ℝ) (x : Vec 3) :
    coords u v x ⬝ᵥ scalarA z j *ᵥ coords u v x =
      -2 * row z⁻¹ j * v^2 - 2 * v * (spatial z⁻¹ *ᵥ x) j := by
  rw [scalarA_mulVec,coords_dot,dotProduct_smul,smul_eq_mul,dotProduct_comm x]
  change u * 0 + (v * (-2 * row z⁻¹ j * v - (spatial z⁻¹ *ᵥ x) j) +
    -v * (spatial z⁻¹ *ᵥ x) j) = _
  ring

theorem scalarA₀_posDef {z : Sym 4} (hz : z ∈ admissible) :
    (scalarA₀ z.val).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (scalarA₀_symm (symm z)))
  intro y hy
  rw [star_trivial]
  obtain ⟨u,v,x,rfl⟩ := coords_surjective y
  rw [scalarA₀_form]
  have ha := neg_pos.mpr hz.2.1
  by_cases hx : x = 0
  · subst x
    rw [zero_dotProduct,add_zero]
    by_cases hv : v = 0
    · subst v
      have hu : u ≠ 0 := fun h => hy (by rw [h]; funext i; fin_cases i <;> rfl)
      rw [sq 0,zero_mul,mul_zero,add_zero]
      exact sq_pos_of_ne_zero hu
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos ha (sq_pos_of_ne_zero hv))
  · have hq := hz.2.2.dotProduct_mulVec_pos hx
    rw [star_trivial] at hq
    exact add_pos_of_nonneg_of_pos (by positivity) hq

private theorem smooth_matrix {F : Mat 4 → Mat 5}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun z => F z i j) {z | IsUnit z}) :
    ContDiffOn ℝ ∞ F {z | IsUnit z} :=
  (Matrix.ofLinearEquiv ℝ : (Fin 5 → Fin 5 → ℝ) ≃ₗ[ℝ] Mat 5).toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => h i j)

private theorem smooth_entry (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : Mat 4 => z⁻¹ i j) {z | IsUnit z} :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.comp_contDiffOn
    ((matrix_inverse_smooth (Fin 4)).2.1.mono fun z hz =>
      isUnit_iff_ne_zero.mp (z.isUnit_iff_isUnit_det.mp hz))

theorem scalarA₀_smooth : ContDiffOn ℝ ∞ scalarA₀ {z | IsUnit z} := by
  apply smooth_matrix
  intro i j
  cases i using Fin.cases with
  | zero => exact contDiffOn_const
  | succ i =>
    cases j using Fin.cases with
    | zero => exact contDiffOn_const
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (smooth_entry 0 0).neg
        | succ _ => exact contDiffOn_const
      | succ i =>
        cases j using Fin.cases with
        | zero => exact contDiffOn_const
        | succ j => exact smooth_entry i.succ j.succ

theorem scalarA_smooth (j : Fin 3) : ContDiffOn ℝ ∞ (fun z => scalarA z j) {z | IsUnit z} := by
  apply smooth_matrix
  intro i k
  cases i using Fin.cases with
  | zero => exact contDiffOn_const
  | succ i =>
    cases k using Fin.cases with
    | zero => exact contDiffOn_const
    | succ k =>
      cases i using Fin.cases with
      | zero =>
        cases k using Fin.cases with
        | zero => exact contDiffOn_const.mul (smooth_entry 0 j.succ)
        | succ k => exact (smooth_entry j.succ k.succ).neg
      | succ i =>
        cases k using Fin.cases with
        | zero => exact (smooth_entry j.succ i.succ).neg
        | succ _ => exact contDiffOn_const

theorem A₀_smooth (q : ℕ) : ContDiffOn ℝ ∞ (A₀ q) {z | IsUnit z} :=
  (tensor q).contDiff.comp_contDiffOn scalarA₀_smooth

theorem A_smooth (q : ℕ) (j : Fin 3) : ContDiffOn ℝ ∞ (fun z => A q z j) {z | IsUnit z} :=
  (tensor q).contDiff.comp_contDiffOn (scalarA_smooth j)

end Curvature.Einstein.Frozen
