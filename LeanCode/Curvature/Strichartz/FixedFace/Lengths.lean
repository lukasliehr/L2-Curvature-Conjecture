import Curvature.Connection.Classes.TemporalBound
import Curvature.ProductSlab.Cut

/-!
# Lengths of the full connection arrays

For `st:fm149-1:wave-data`(3). The coefficient bound of the wave data uses square sums over all
lowered matrix entries, while the energy estimates use the strictly upper triangular entries. The
lowered matrices are skew, also after differentiation of the entries, so the full square sum is
twice the other one. Hence the full bound implies the condition of a cut with the same constant.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strichartz.FixedFace

open Angular (Space)
open Atoms (connection)
open Connection (Mat matrix upperSquares lower)
open ProductSlab (Framed Window)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- The square sum of all sixteen entries of a matrix. -/
def entrySquares (B : Mat) : ℝ := ∑ α, ∑ γ, B α γ ^ 2

theorem upperSquares_le (B : Mat) : upperSquares B ≤ entrySquares B := by
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun γ _ => ?_
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

/-- For a skew matrix the full square sum is twice the sum over the entries above the diagonal. -/
theorem entrySquares_skew {B : Mat} (h : ∀ α γ, B α γ = -B γ α) :
    entrySquares B = 2 * upperSquares B := by
  have hd (α : Fin 4) : B α α = 0 := by linarith [h α α]
  simp only [entrySquares,upperSquares,Fin.sum_univ_four,hd]
  rw [h 1 0,h 2 0,h 2 1,h 3 0,h 3 1,h 3 2]
  simp
  ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

section Pointwise

variable (C : Connection.Setting I g t) (p : M)

/-- The length `|A|` over all entries of the three matrices `A_j`. -/
def spatialFull : ℝ := √(∑ j : Fin 3, entrySquares (connection C j.succ p))

/-- The length `|dA|` over all entries and all derivative indices. -/
def spatialGradFull : ℝ := √(∑ j : Fin 3, ∑ i : Fin 3,
  entrySquares (matrix (Connection.D I (C.e i.succ)) (connection C j.succ) p))

/-- The length `|A₀|` over all entries. -/
def temporalFull : ℝ := √(entrySquares (connection C 0 p))

/-- The length `|dA₀|` over all entries and all derivative indices. -/
def temporalGradFull : ℝ := √(∑ i : Fin 3,
  entrySquares (matrix (Connection.D I (C.e i.succ)) (connection C 0) p))

/-- The length `|TA₀|` over all entries. -/
def temporalTimeFull : ℝ := √(entrySquares (matrix (Connection.D I (C.e 0)) (connection C 0) p))

theorem connection_skew (μ α γ : Fin 4) : connection C μ p α γ = -connection C μ p γ α :=
  Connection.Setting.lower_A μ α γ

theorem connection_deriv_skew (μ ν α γ : Fin 4) :
    matrix (Connection.D I (C.e μ)) (connection C ν) p α γ =
      -matrix (Connection.D I (C.e μ)) (connection C ν) p γ α := by
  have h : (fun q => connection C ν q α γ) = fun q => -connection C ν q γ α :=
    funext fun q => connection_skew C q ν α γ
  change Connection.D I (C.e μ) (fun q => connection C ν q α γ) p =
    -Connection.D I (C.e μ) (fun q => connection C ν q γ α) p
  rw [h]
  exact DFunLike.congr_fun mvfderiv_fun_neg (C.e μ p)

/-- The full lengths are `√2` times the lengths of the entries above the diagonal. -/
theorem full_lengths :
    spatialFull C p = √2 * ProductSlab.spatialLen C p ∧
      spatialGradFull C p = √2 * ProductSlab.spatialGradLen C p ∧
      temporalFull C p = √2 * ProductSlab.temporalLen C p ∧
      temporalGradFull C p = √2 * ProductSlab.temporalGradLen C p ∧
      temporalTimeFull C p = √2 * ProductSlab.temporalTimeLen C p := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [spatialFull,ProductSlab.spatialLen,← Real.sqrt_mul (by norm_num),
      Atoms.spatialConnectionSq,Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => entrySquares_skew (connection_skew C p _))
  · rw [spatialGradFull,ProductSlab.spatialGradLen,← Real.sqrt_mul (by norm_num),Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [Atoms.spatialMatrixDerivativeSq,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => entrySquares_skew (connection_deriv_skew C p _ _)
  · rw [temporalFull,ProductSlab.temporalLen,← Real.sqrt_mul (by norm_num),
      entrySquares_skew (connection_skew C p _)]
  · rw [temporalGradFull,ProductSlab.temporalGradLen,← Real.sqrt_mul (by norm_num),
      Atoms.spatialMatrixDerivativeSq,Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ =>
      entrySquares_skew (connection_deriv_skew C p _ _))
  · rw [temporalTimeFull,ProductSlab.temporalTimeLen,← Real.sqrt_mul (by norm_num),
      entrySquares_skew (connection_deriv_skew C p _ _)]

/-- The entries above the diagonal have at most the full length. -/
theorem upper_lengths_le :
    ProductSlab.spatialLen C p ≤ spatialFull C p ∧
      ProductSlab.spatialGradLen C p ≤ spatialGradFull C p ∧
      ProductSlab.temporalLen C p ≤ temporalFull C p ∧
      ProductSlab.temporalGradLen C p ≤ temporalGradFull C p ∧
      ProductSlab.temporalTimeLen C p ≤ temporalTimeFull C p :=
  ⟨Real.sqrt_le_sqrt (Finset.sum_le_sum fun _ _ => upperSquares_le _),
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      upperSquares_le _),
    Real.sqrt_le_sqrt (upperSquares_le _),
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun _ _ => upperSquares_le _),
    Real.sqrt_le_sqrt (upperSquares_le _)⟩

end Pointwise

section Norms

variable {S : ℝ} (D : Framed S) (W : Window S)

/-- The left side of the bound of `st:fm149-1:wave-data`(3), with the square sums over all lowered
matrix entries and derivative indices. Intersection norms are sums of slice norms. -/
def fullCoefficientSize : ℝ≥0∞ :=
  ProductSlab.Framed.timeNorm W ⊤ (fun r => D.norm W 2 (spatialFull (D.setting W)) r +
    D.norm W 3 (spatialFull (D.setting W)) r + D.norm W 6 (spatialFull (D.setting W)) r) +
  D.mixed W ⊤ 2 (spatialGradFull (D.setting W)) +
  ProductSlab.Framed.timeNorm W ⊤ (fun r => D.norm W 4 (temporalFull (D.setting W)) r +
    D.norm W 6 (temporalFull (D.setting W)) r) +
  D.mixed W ⊤ 2 (temporalGradFull (D.setting W)) +
  D.mixed W 2 ⊤ (temporalFull (D.setting W)) +
  D.mixed W 2 (42/13) (temporalTimeFull (D.setting W)) +
  ProductSlab.Framed.timeNorm W ⊤ (fun r => D.norm W 3 (ProductSlab.lapseLen (D.setting W)) r +
    D.norm W ⊤ (ProductSlab.lapseLen (D.setting W)) r) +
  D.mixed W ⊤ 2 (ProductSlab.gradLen (D.setting W) ((D.setting W).T (D.n W)))

variable {D W}

theorem norm_le_norm {u v : W.J × Space → ℝ} (hu : ∀ q, 0 ≤ u q) (h : ∀ q, u q ≤ v q)
    (p : ℝ≥0∞) (r : W.J) : D.norm W p u r ≤ D.norm W p v r :=
  eLpNorm_mono_real fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hu _)]
    exact h _

theorem timeNorm_le_timeNorm {F G : W.J → ℝ≥0∞} (h : ∀ r, F r ≤ G r) (q : ℝ≥0∞) :
    ProductSlab.Framed.timeNorm W q F ≤ ProductSlab.Framed.timeNorm W q G :=
  eLpNorm_mono_enorm fun r => h r

/-- The bound for the full arrays gives the bound of a cut with the same constant. -/
theorem coefficientSize_le : D.coefficientSize W ≤ fullCoefficientSize D W := by
  have hl := upper_lengths_le (D.setting W)
  have h₁ := norm_le_norm (D := D) (W := W) (fun _ => Real.sqrt_nonneg _) fun q => (hl q).1
  have h₂ := norm_le_norm (D := D) (W := W) (fun _ => Real.sqrt_nonneg _) fun q => (hl q).2.1
  have h₃ := norm_le_norm (D := D) (W := W) (fun _ => Real.sqrt_nonneg _) fun q => (hl q).2.2.1
  have h₄ := norm_le_norm (D := D) (W := W) (fun _ => Real.sqrt_nonneg _) fun q => (hl q).2.2.2.1
  have h₅ := norm_le_norm (D := D) (W := W) (fun _ => Real.sqrt_nonneg _) fun q => (hl q).2.2.2.2
  unfold ProductSlab.Framed.coefficientSize fullCoefficientSize ProductSlab.Framed.mixed
  gcongr ?_ + ?_ + ?_ + ?_ + ?_ + ?_ + _ + _
  · exact timeNorm_le_timeNorm (fun r => add_le_add (add_le_add (h₁ _ r) (h₁ _ r)) (h₁ _ r)) _
  · exact timeNorm_le_timeNorm (h₂ _) _
  · exact timeNorm_le_timeNorm (fun r => add_le_add (h₃ _ r) (h₃ _ r)) _
  · exact timeNorm_le_timeNorm (h₄ _) _
  · exact timeNorm_le_timeNorm (h₃ _) _
  · exact timeNorm_le_timeNorm (h₅ _) _

end Norms
end Curvature.Strichartz.FixedFace
