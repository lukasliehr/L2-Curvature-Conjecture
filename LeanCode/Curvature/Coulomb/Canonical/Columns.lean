import Curvature.Alignment.MatrixRoots
import Curvature.Coulomb.Data.ConnectionPaths
import Curvature.Coulomb.Window.Coefficients
import Curvature.Harmonic.Finish.Energy.Regular

/-!
# The columns of the inverse square root

For `st:coulomb:canonical-lemma`. A metric at distance at most `1/2` from the identity takes its
values in one ball of matrices. On this ball the inverse and the inverse square root of the
symmetric part are smooth functions of the matrix. The columns of `g^{-1/2}` are orthonormal, since
`g^{-1/2} g g^{-1/2} = 1`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Metric
open scoped ENNReal ContDiff Manifold Topology Matrix Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Canonical

open Alignment.MatrixRoots (cone invRoot invRoot_smooth invRoot_pos invRoot_sq isOpen_cone)
open CoordinateDensity (matrix form)
open Einstein (Sym)
open Harmonic (X)
open MetricWeights (Comparable)
open Parabolic.Graph.Coefficient (project project_eq)
open Sobolev (axis)

local notation "I" => 𝓘(ℝ, X)

/-! ### The functions of the matrix -/

/-- The symmetric part of a matrix. -/
def symPart : Mat₃ →L[ℝ] Sym 3 :=
  (project 3).comp ((1/2:ℝ) • (ContinuousLinearMap.id ℝ Mat₃ + LinearMap.toContinuousLinearMap
    (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap))

theorem symPart_val (G : Mat₃) : (symPart G).val = (1/2:ℝ) • (G + Gᵀ) := by
  refine project_eq ?_
  change ((1/2:ℝ) • (G + Gᵀ))ᵀ = (1/2:ℝ) • (G + Gᵀ)
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

theorem symPart_symm {G : Mat₃} (h : G.IsSymm) : (symPart G).val = G := by
  rw [symPart_val, h.eq, ← two_smul ℝ, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- The matrices whose symmetric part is positive definite. -/
def positive : Set Mat₃ := {G | symPart G ∈ cone 3}

theorem positive_open : IsOpen positive := (isOpen_cone 3).preimage symPart.continuous

/-- The matrices at distance at most `1/2` from the identity. -/
def band : Set Mat₃ := closedBall 1 (1/2)

theorem band_compact : IsCompact band := isCompact_closedBall _ _

theorem mem_band {G : Mat₃} : G ∈ band ↔ ‖G - 1‖ ≤ 1/2 := mem_closedBall_iff_norm

/-- The quadratic form of a matrix is the one of its symmetric part. -/
theorem symPart_form (G : Mat₃) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (symPart G).val *ᵥ v = v ⬝ᵥ G *ᵥ v := by
  have h : v ⬝ᵥ Gᵀ *ᵥ v = v ⬝ᵥ G *ᵥ v := by
    rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]
  rw [symPart_val, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, h,
    smul_eq_mul]
  ring

theorem band_form {G : Mat₃} (h : G ∈ band) (v : X) : 1/2 * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ G *ᵥ v.ofLp ∧
    v.ofLp ⬝ᵥ G *ᵥ v.ofLp ≤ 3/2 * ‖v‖ ^ 2 := by
  have hb := Harmonic.Finish.Energy.close_bounds (mem_band.mp h) v
  have he : ⟪euclideanOperator G v, v⟫ = v.ofLp ⬝ᵥ G *ᵥ v.ofLp := by
    rw [euclideanOperator_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rwa [he] at hb

theorem band_positive : band ⊆ positive := fun G hG => by
  refine Alignment.MatrixRoots.subset_cone 3 (m := 1/2) (M := 3/2) (by norm_num) fun v => ?_
  rw [symPart_form]
  exact band_form hG v

/-- The inverse square root of the symmetric part. -/
def rootMap (G : Mat₃) : Mat₃ := invRoot (symPart G)

/-- The inverse of the symmetric part. -/
def inverseMap (G : Mat₃) : Mat₃ := Alignment.MatrixRoots.inverse (symPart G)

theorem rootMap_smooth : ContDiffOn ℝ ∞ rootMap positive :=
  (invRoot_smooth 3).comp symPart.contDiff.contDiffOn fun _ h => h

theorem inverseMap_smooth : ContDiffOn ℝ ∞ inverseMap positive :=
  (Alignment.MatrixRoots.inverse_smooth 3).comp symPart.contDiff.contDiffOn fun _ h => h

theorem rootMap_pos {G : Mat₃} (h : G ∈ positive) : (rootMap G).PosDef := invRoot_pos h

theorem rootMap_symm {G : Mat₃} (h : G ∈ positive) : (rootMap G)ᵀ = rootMap G :=
  (Matrix.isHermitian_iff_isSymm.mp (rootMap_pos h).isHermitian).eq

theorem inverseMap_symm {G : Mat₃} (h : G.IsSymm) : inverseMap G = G⁻¹ :=
  congrArg (·⁻¹) (symPart_symm h)

theorem rootMap_sq {G : Mat₃} (h : G ∈ positive) (hs : G.IsSymm) : rootMap G ^ 2 = G⁻¹ :=
  (invRoot_sq h).trans (congrArg (·⁻¹) (symPart_symm hs))

theorem unit_of_positive {G : Mat₃} (h : G ∈ positive) (hs : G.IsSymm) : IsUnit G.det := by
  have hp : (symPart G).val.PosDef := h
  rw [symPart_symm hs] at hp
  exact isUnit_iff_ne_zero.mpr hp.det_pos.ne'

theorem root_product {G : Mat₃} (h : G ∈ positive) (hs : G.IsSymm) :
    (rootMap G)ᵀ * G * rootMap G = 1 := by
  rw [rootMap_symm h]
  have h₁ : rootMap G * (rootMap G * G) = 1 := by
    rw [← mul_assoc, ← sq, rootMap_sq h hs, Matrix.nonsing_inv_mul _ (unit_of_positive h hs)]
  exact mul_eq_one_comm.mp h₁

/-! ### Metrics close to the identity -/

variable {g : BilinearField I X}

theorem matrix_band (hg : IsRiemannian I g) (h : eLpNorm (deviation g) ⊤ volume ≤ 1/2) (x : X) :
    matrix g x ∈ band := by
  have hc : Continuous fun y => ‖deviation g y‖ := (deviation_smooth hg).continuous.norm
  have h₁ : ∀ᵐ y : X, ‖deviation g y‖ ≤ 1/2 := by
    rw [eLpNorm_exponent_top] at h
    filter_upwards [enorm_ae_le_eLpNormEssSup (deviation g) volume] with y hy
    have := ENNReal.toReal_mono (by simp) (hy.trans h)
    simpa using this
  have h₂ : closure {y : X | ‖deviation g y‖ ≤ 1/2} = univ :=
    (Measure.dense_of_ae h₁).closure_eq
  rw [(isClosed_le hc continuous_const).closure_eq] at h₂
  exact mem_band.mpr (h₂ ▸ mem_univ x : x ∈ {y : X | ‖deviation g y‖ ≤ 1/2})

theorem comparable_of_band (h : ∀ x, matrix g x ∈ band) : Comparable g 4 := fun x v => by
  have hb := band_form (h x) v
  rw [show v.ofLp ⬝ᵥ matrix g x *ᵥ v.ofLp = g x v v from CoordinateDensity.quadratic g x v] at hb
  constructor <;> nlinarith [hb.1, hb.2, sq_nonneg ‖v‖]

/-- The columns of the inverse square root of the metric. -/
def columns (g : BilinearField I X) (j : Fin 3) (x : X) : X :=
  WithLp.toLp 2 fun i => rootMap (matrix g x) i j

theorem frameArray_columns (g : BilinearField I X) (x : X) :
    (frameArray fun j => columns g j x) = rootMap (matrix g x) := rfl

variable (hg : IsRiemannian I g) (h : ∀ x, matrix g x ∈ band)
include hg h

theorem root_matrix_smooth : ContDiff ℝ ∞ fun x => rootMap (matrix g x) :=
  rootMap_smooth.comp_contDiff (matrix_smooth hg) fun x => band_positive (h x)

theorem columns_smooth (j : Fin 3) : ContDiff ℝ ∞ (columns g j) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i => smooth_matrix.mp (root_matrix_smooth hg h) i j)

/-- The columns are the positive inverse square root of the metric. -/
theorem columns_root (x : X) : (frameArray fun j => columns g j x).PosDef ∧
    (frameArray fun j => columns g j x) ^ 2 = (matrix g x)⁻¹ :=
  ⟨rootMap_pos (band_positive (h x)), rootMap_sq (band_positive (h x)) (matrix_symm hg x)⟩

theorem columns_frame : Frame g (columns g) where
  smooth j := (contMDiffOn_vectorSpace_iff_contDiffOn (V := columns g j)).mpr
    (columns_smooth hg h j).contDiffOn
  orthonormal x j k := by
    have h₁ := form_frame (g := g) x (fun j => columns g j x) (fun j => columns g j x) j k
    rw [frameArray_columns, root_product (band_positive (h x)) (matrix_symm hg x)] at h₁
    exact h₁.symm.trans (Matrix.one_apply ..)

end Curvature.Coulomb.Canonical
