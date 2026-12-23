import Curvature.Einstein.Signature
import Curvature.Wave.Normal.Blocks
import Curvature.Wave.ReductionCoefficients
import Curvature.Wave.TimeMultipliers.Mixed
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Normal metrics on a closed slab

For `st:fd160-1:normal-system`. The coefficients of `-n²dt²+g` are smooth on `[a,b] × ℝ³`, with
one-sided time derivatives at the caps, `1/2 ≤ n ≤ 1` and `Λ⁻¹e ≤ g ≤ Λe`. The coefficients
`ρ = n√det g`, `μ = ρn⁻²` and `h = ρg⁻¹` are smooth, and the eigenvalue bounds of g give
`Λ^{-3/2} ≤ μ ≤ 2Λ^{3/2}` and `½Λ^{-5/2} ≤ h ≤ Λ^{5/2}`.
-/

open Matrix Set
open scoped ContDiff RealInnerProductSpace Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Wave.Normal

open CoordinateMetric (Mat)
open Einstein (block)

section Algebra

variable {r : ℝ} {H : Mat 3}

/-- The matrix of the metric `-r²dt² + H`. -/
def normalMatrix (r : ℝ) (H : Mat 3) : Mat 4 := block (-(r ^ 2)) 0 0 H

theorem normal_inverse (hr : 0 < r) (hH : H.PosDef) :
    (normalMatrix r H)⁻¹ = block (-(r ^ 2)⁻¹) 0 0 H⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  have hu := H.mul_nonsing_inv (H.isUnit_iff_isUnit_det.mp hH.isUnit)
  rw [normalMatrix,Einstein.block_mul,hu]
  have h : -(r ^ 2) * -(r ^ 2)⁻¹ = 1 := by
    rw [neg_mul_neg,mul_inv_cancel₀ (pow_pos hr 2).ne']
  simp [h]

theorem normal_lorentz (hr : 0 < r) (hH : H.PosDef) :
    CoordinateMetric.Lorentz (d := 3) (normalMatrix r H) where
  symm := by
    rw [Matrix.IsSymm,normalMatrix,Einstein.block_transpose,
      (Matrix.isHermitian_iff_isSymm.mp hH.isHermitian).eq]
  unit := by
    refine IsUnit.of_mul_eq_one (block (-(r ^ 2)⁻¹) 0 0 H⁻¹) ?_
    have hu := H.mul_nonsing_inv (H.isUnit_iff_isUnit_det.mp hH.isUnit)
    rw [normalMatrix,Einstein.block_mul,hu]
    have h : -(r ^ 2) * -(r ^ 2)⁻¹ = 1 := by
      rw [neg_mul_neg,mul_inv_cancel₀ (pow_pos hr 2).ne']
    simp [h]
  index := (Einstein.diagonal_indices (neg_lt_zero.mpr (pow_pos hr 2)) hH).2

theorem normal_lapse (hr : 0 < r) : CoordinateMetric.n (d := 3) (normalMatrix r H) = r := by
  have hb : CoordinateMetric.β (d := 3) (normalMatrix r H) = 0 := Matrix.mulVec_zero _
  rw [CoordinateMetric.n,CoordinateMetric.shiftSq,hb,zero_dotProduct]
  change √(0 - -(r ^ 2)) = r
  rw [zero_sub,neg_neg,Real.sqrt_sq hr.le]

theorem normal_density (hr : 0 < r) (hH : H.PosDef) :
    CoordinateMetric.ρ (d := 3) (normalMatrix r H) = r * √H.det := by
  rw [CoordinateMetric.density (d := 3) (normal_lorentz hr hH) hH,normal_lapse hr]
  rfl

end Algebra

section Smooth

variable {D : Set (Point 3)} {q : ℕ} {A : Point 3 → Mat q}

theorem smooth_entry (h : ContDiffOn ℝ ∞ A D) (i j : Fin q) : ContDiffOn ℝ ∞ (fun p => A p i j) D :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.comp_contDiffOn h

theorem smooth_det (h : ContDiffOn ℝ ∞ A D) : ContDiffOn ℝ ∞ (fun p => (A p).det) D := by
  simp only [Matrix.det_apply]
  refine ContDiffOn.sum fun σ _ => ?_
  have hp : ContDiffOn ℝ ∞ (fun p => ∏ i, A p (σ i) i) D :=
    contDiffOn_prod fun i _ => smooth_entry h _ _
  exact (hp.const_smul ((Equiv.Perm.sign σ : ℤ) : ℝ)).congr fun p _ => by
    rw [Units.smul_def,zsmul_eq_mul,smul_eq_mul]

theorem smooth_operator (h : ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) D) :
    ContDiffOn ℝ ∞ (fun p => euclideanOperator (A p)) D := by
  refine contDiffOn_clm_apply.mpr fun U => contDiffOn_euclidean.mpr fun i => ?_
  change ContDiffOn ℝ ∞ (fun p => ∑ j, A p i j * U j) D
  exact ContDiffOn.sum fun j _ => (h i j).mul contDiffOn_const

end Smooth

/-- The closed slab `[a,b] × ℝ³`. -/
abbrev strip (a b : ℝ) : Set (Point 3) := Icc a b ×ˢ univ

/-- Lapse and spatial metric of `st:fd160-1:normal-system`. -/
structure NormalMetric (a b Λ : ℝ) where
  n : Point 3 → ℝ
  g : Point 3 → Mat 3
  lt : a < b
  one_le : 1 ≤ Λ
  smooth_n : ContDiffOn ℝ ∞ n (strip a b)
  smooth_g : ContDiffOn ℝ ∞ g (strip a b)
  lapse : ∀ {p}, p ∈ strip a b → n p ∈ Icc (1/2:ℝ) 1
  symm : ∀ {p}, p ∈ strip a b → (g p).IsSymm
  bounds : ∀ {p}, p ∈ strip a b → ∀ v : Eucl 3,
    Λ⁻¹ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ g p *ᵥ v.ofLp ∧ v.ofLp ⬝ᵥ g p *ᵥ v.ofLp ≤ Λ * ‖v‖ ^ 2

namespace NormalMetric

variable {a b Λ : ℝ} (N : NormalMetric a b Λ)

/-- The density `ρ = n√det g`. -/
def ρ (p : Point 3) : ℝ := N.n p * √(N.g p).det

/-- The coefficient `μ = ρn⁻²`. -/
def μ (p : Point 3) : ℝ := N.ρ p * (N.n p ^ 2)⁻¹

/-- The coefficients `h^{ij} = ρg^{ij}`. -/
def h (p : Point 3) : Mat 3 := N.ρ p • (N.g p)⁻¹

/-- The spacetime metric `-n²dt²+g`. -/
def metric (p : Point 3) : Mat 4 := normalMatrix (N.n p) (N.g p)

include N in
theorem pos : 0 < Λ := zero_lt_one.trans_le N.one_le

variable {p : Point 3} (hp : p ∈ strip a b)
include hp

theorem n_pos : 0 < N.n p := (by norm_num : (0:ℝ) < 1/2).trans_le (N.lapse hp).1

theorem posDef : (N.g p).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (N.symm hp)) fun v hv => ?_
  rw [star_trivial]
  have hw : 0 < ‖(WithLp.toLp 2 v : Eucl 3)‖ :=
    norm_pos_iff.mpr fun h => hv (congrArg WithLp.ofLp h)
  exact (mul_pos (inv_pos.mpr N.pos) (pow_pos hw 2)).trans_le (N.bounds hp (WithLp.toLp 2 v)).1

theorem lorentz : CoordinateMetric.Lorentz (d := 3) (N.metric p) :=
  normal_lorentz (N.n_pos hp) (N.posDef hp)

theorem metric_inverse : (N.metric p)⁻¹ = block (-(N.n p ^ 2)⁻¹) 0 0 (N.g p)⁻¹ :=
  normal_inverse (N.n_pos hp) (N.posDef hp)

theorem metric_density : CoordinateMetric.ρ (d := 3) (N.metric p) = N.ρ p :=
  normal_density (N.n_pos hp) (N.posDef hp)

theorem ρ_pos : 0 < N.ρ p := mul_pos (N.n_pos hp) (Real.sqrt_pos.mpr (N.posDef hp).det_pos)

theorem μ_pos : 0 < N.μ p := mul_pos (N.ρ_pos hp) (inv_pos.mpr (pow_pos (N.n_pos hp) 2))

theorem h_symm : (N.h p).IsSymm := by
  rw [Matrix.IsSymm,h,Matrix.transpose_smul,(N.symm hp).inv.eq]

/-- The density `√det g` lies between `Λ^{-3/2}` and `Λ^{3/2}`. -/
theorem sqrt_det_bounds : Λ ^ (-(3/2:ℝ)) ≤ √(N.g p).det ∧ √(N.g p).det ≤ Λ ^ (3/2:ℝ) := by
  have hΛ := N.pos
  obtain ⟨h₁,h₂⟩ := (positive_matrix_bounds (N.symm hp) (inv_pos.mpr hΛ)
    ((inv_le_one_of_one_le₀ N.one_le).trans N.one_le) (N.bounds hp)).2.1
  have hq : √(Λ ^ 3) = Λ ^ (3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul hΛ.le]
    norm_num
  constructor
  · rw [Real.rpow_neg hΛ.le,← hq,← Real.sqrt_inv,← inv_pow]
    exact Real.sqrt_le_sqrt h₁
  · rw [← hq]
    exact Real.sqrt_le_sqrt h₂

theorem inverse_bounds (v : Eucl 3) : Λ⁻¹ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (N.g p)⁻¹ *ᵥ v.ofLp ∧
    v.ofLp ⬝ᵥ (N.g p)⁻¹ *ᵥ v.ofLp ≤ Λ * ‖v‖ ^ 2 := by
  have H := (positive_matrix_bounds (N.symm hp) (inv_pos.mpr N.pos)
    ((inv_le_one_of_one_le₀ N.one_le).trans N.one_le) (N.bounds hp)).2.2 v
  rwa [inv_inv] at H

theorem μ_eq : N.μ p = (N.n p)⁻¹ * √(N.g p).det := by
  have hn := (N.n_pos hp).ne'
  rw [μ,ρ]
  field_simp

theorem μ_bounds : Λ ^ (-(3/2:ℝ)) ≤ N.μ p ∧ N.μ p ≤ 2 * Λ ^ (3/2:ℝ) := by
  obtain ⟨h₁,h₂⟩ := N.sqrt_det_bounds hp
  have hn := N.n_pos hp
  rw [N.μ_eq hp]
  constructor
  · exact h₁.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _)
      ((one_le_inv₀ hn).mpr (N.lapse hp).2))
  · refine mul_le_mul ?_ h₂ (Real.sqrt_nonneg _) zero_le_two
    rw [inv_le_comm₀ hn zero_lt_two]
    exact (one_div (2:ℝ) ▸ (N.lapse hp).1)

omit hp in
theorem h_form (v : Fin 3 → ℝ) : v ⬝ᵥ N.h p *ᵥ v = N.ρ p * (v ⬝ᵥ (N.g p)⁻¹ *ᵥ v) := by
  rw [h,smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem h_bounds (v : Eucl 3) : (1/2 * Λ ^ (-(5/2:ℝ))) * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ N.h p *ᵥ v.ofLp ∧
    v.ofLp ⬝ᵥ N.h p *ᵥ v.ofLp ≤ Λ ^ (5/2:ℝ) * ‖v‖ ^ 2 := by
  have hΛ := N.pos
  obtain ⟨h₁,h₂⟩ := N.sqrt_det_bounds hp
  obtain ⟨h₃,h₄⟩ := N.inverse_bounds hp v
  obtain ⟨h₅,h₆⟩ := N.lapse hp
  have hs := sq_nonneg ‖v‖
  have hw := (mul_nonneg (inv_nonneg.mpr hΛ.le) hs).trans h₃
  have e₁ : Λ ^ (-(5/2:ℝ)) = Λ ^ (-(3/2:ℝ)) * Λ⁻¹ := by
    rw [← Real.rpow_neg_one,← Real.rpow_add hΛ]
    norm_num
  have e₂ : Λ ^ (5/2:ℝ) = Λ ^ (3/2:ℝ) * Λ := by
    conv_rhs => rw [← Real.rpow_one Λ,← Real.rpow_mul hΛ.le,← Real.rpow_add hΛ]
    norm_num
  have hr₁ : 1/2 * Λ ^ (-(3/2:ℝ)) ≤ N.ρ p :=
    mul_le_mul h₅ h₁ (Real.rpow_nonneg hΛ.le _) (by linarith)
  have hr₂ : N.ρ p ≤ Λ ^ (3/2:ℝ) := (mul_le_of_le_one_left (Real.sqrt_nonneg _) h₆).trans h₂
  rw [N.h_form,e₁,e₂]
  constructor
  · calc _ = 1/2 * Λ ^ (-(3/2:ℝ)) * (Λ⁻¹ * ‖v‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul hr₁ h₃ (mul_nonneg (inv_nonneg.mpr hΛ.le) hs) (N.ρ_pos hp).le
  · calc _ ≤ Λ ^ (3/2:ℝ) * (Λ * ‖v‖ ^ 2) := mul_le_mul hr₂ h₄ hw (Real.rpow_nonneg hΛ.le _)
      _ = _ := by ring

omit hp

theorem smooth_ρ : ContDiffOn ℝ ∞ N.ρ (strip a b) :=
  N.smooth_n.mul ((smooth_det N.smooth_g).sqrt fun _ hp => (N.posDef hp).det_pos.ne')

theorem smooth_μ : ContDiffOn ℝ ∞ N.μ (strip a b) :=
  N.smooth_ρ.mul ((N.smooth_n.pow 2).inv fun _ hp => (pow_pos (N.n_pos hp) 2).ne')

theorem smooth_inverse : ContDiffOn ℝ ∞ (fun p => (N.g p)⁻¹) (strip a b) :=
  (Einstein.matrix_inverse_smooth (Fin 3)).2.1.comp N.smooth_g fun _ hp => (N.posDef hp).det_pos.ne'

theorem smooth_h (i j : Fin 3) : ContDiffOn ℝ ∞ (fun p => N.h p i j) (strip a b) :=
  N.smooth_ρ.mul (smooth_entry N.smooth_inverse i j)

end NormalMetric
end Curvature.Wave.Normal
