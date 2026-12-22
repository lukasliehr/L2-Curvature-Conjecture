import Curvature.Exterior.SymbolJets.Calculus
import Curvature.Exterior.PhaseInverse
import Curvature.Exterior.Star

/-!
# Matrix, lapse and momentum jets for the normalization maps

For `st:fd094-2:symbol-jets`, use the symmetric part to form an
everywhere defined map into the domain space of the normalization.
On a symmetric matrix this leaves the coefficient unchanged.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology Real RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.SymbolJets

open Einstein (Mat Sym)
open Angular (Space)
open Weighted.TensorChange (Comparable)
open Optical.PositiveMaps (Input Output pack comparison Φ)
open Optical.JetProducts (jet)

set_option synthInstance.maxSize 3072

def symPart : Mat 3 →L[ℝ] Sym 3 :=
  LinearMap.toContinuousLinearMap (selfAdjointPart ℝ : Mat 3 →ₗ[ℝ] Sym 3)

theorem symPart_eq {A : Mat 3} (ha : A.IsSymm) : (symPart A).val = A :=
  IsSelfAdjoint.coe_selfAdjointPart_apply ℝ
    (Matrix.isHermitian_iff_isSelfAdjoint.mp (Matrix.isHermitian_iff_isSymm.mpr ha))

theorem symPart_le (A : Mat 3) : ‖symPart A‖ ≤ ‖A‖ := by
  change ‖(⅟ (2:ℝ)) • (A + star A)‖ ≤ ‖A‖
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    norm_smul, invOf_eq_inv, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (norm_add_le A Aᵀ) (by positivity)).trans_eq
    (by rw [frobenius_transpose]; ring)

variable {E : Type}
    {G G' : E → Mat 3} {a a' : E → ℝ} {P P' : E → Space} {x : E} {Λ : ℝ}

def args (G : E → Mat 3) (a : E → ℝ) (P : E → Space) (x : E) : Input :=
  pack (symPart (G x)) (a x) (P x)

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem args_smooth (hG : ContDiffAt ℝ ∞ G x) (ha : ContDiffAt ℝ ∞ a x)
    (hP : ContDiffAt ℝ ∞ P x) : ContDiffAt ℝ ∞ (args G a P) x :=
  pair_smooth (symPart.contDiff.contDiffAt.comp x hG) (pair_smooth ha hP)

theorem args_jet (hG : ContDiffAt ℝ ∞ G x) (ha : ContDiffAt ℝ ∞ a x)
    (hP : ContDiffAt ℝ ∞ P x) (m : ℕ) :
    jet m (args G a P) x ≤ jet m G x + (jet m a x + jet m P x) :=
  (pair (symPart.contDiff.contDiffAt.comp x hG) (pair_smooth ha hP) m).trans
    (add_le_add (post symPart symPart_le hG m) (pair ha hP m))

end

theorem args_sub :
    args G a P - args G' a' P' = args (G - G') (a - a') (P - P') := by
  funext y
  simp only [Pi.sub_apply, args, map_sub]
  rfl

theorem member (hs : (G x).IsSymm) (hc : Comparable (G x) Λ⁻¹ Λ)
    (ha : a x ∈ Icc (1/2:ℝ) 1) (hp : ‖P x‖ ∈ Icc (1/2:ℝ) 2) :
    args G a P x ∈ comparison Λ := by
  refine ⟨?_,ha,hp⟩
  change ∀ v : Space, Λ⁻¹ * ‖v‖^2 ≤ ⟪v, euclideanOperator (symPart (G x)).val v⟫ ∧
    ⟪v, euclideanOperator (symPart (G x)).val v⟫ ≤ Λ * ‖v‖^2
  rw [symPart_eq hs]
  exact PhaseInverse.inner_bounds hc

theorem identity_comparable (hΛ : 1 ≤ Λ) : Comparable 1 Λ⁻¹ Λ := by
  intro v
  rw [matrix_form_inner]
  change Λ⁻¹ * ‖v‖^2 ≤ ⟪v, euclideanOperator 1 v⟫ ∧
    ⟪v, euclideanOperator 1 v⟫ ≤ Λ * ‖v‖^2
  rw [euclideanOperator_one, real_inner_self_eq_norm_sq]
  exact ⟨mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ hΛ),
    le_mul_of_one_le_left (sq_nonneg _) hΛ⟩

theorem output (hs : (G x).IsSymm) :
    Φ (args G a P x) =
      Optical.PositiveMaps.out (a x * √(Star.μ (G x) (P x))) (Star.β (G x) (P x))
        (Star.N (G x) (P x)) (√(Star.μ (G x) (P x))) := by
  rw [args, Star.normalization, symPart_eq hs]

/-- A common constant for the absolute and difference estimates for all
four components, on any normed source with the given input jet bound. -/
theorem compare (m : ℕ) {D : ℝ} (hΛ : 1 ≤ Λ) (hd : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {u v : X → Input} {x : X},
      ContDiffAt ℝ ∞ u x → ContDiffAt ℝ ∞ v x →
      u x ∈ comparison Λ → v x ∈ comparison Λ →
      jet m u x ≤ D → jet m v x ≤ D →
      jet m (Φ ∘ u) x ≤ C ∧ jet m (Φ ∘ u - Φ ∘ v) x ≤ C * jet m (u - v) x := by
  obtain ⟨A,ha,hA⟩ := Optical.PositiveMaps.difference m hΛ hd
  obtain ⟨B,_,hB⟩ := Optical.PositiveMaps.bounded m hΛ
  let K := Optical.JetProducts.C m * D^m * B
  refine ⟨max A K, ha.trans_le (le_max_left _ _), ?_⟩
  intro X _ _ u v x hu hv h₁ h₂ h₃ h₄
  have hf := Optical.PositiveMaps.smooth.contDiffAt
    (Optical.PositiveMaps.opened.mem_nhds (Optical.PositiveMaps.subset hΛ h₁))
  exact ⟨(Optical.JetProducts.composition hf hu hd h₃ (hB _ h₁)).trans (le_max_right _ _),
    (hA hu hv h₁ h₂ h₃ h₄).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) Optical.JetProducts.nonneg)⟩

end Curvature.Exterior.SymbolJets
