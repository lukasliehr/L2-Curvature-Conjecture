import Curvature.Wave.SobolevEnergy.Derivative
import Curvature.Wave.CompactPartial

/-!
# Symmetric integration by parts on the first-order completion

Only the derivative in the chosen coordinate direction is used for
the coefficient. Use real compact smooth approximants for density.

See `st:wave:sobolev-energy`.
-/

open Filter MeasureTheory Set
open scoped SchwartzMap ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Wave
open Sobolev

variable {d q : ℕ} {A B : Coeff d q} {j : Fin d}

private theorem flux_derivative (hs : ∀ x, IsSelfAdjoint (A x))
    (hd : ∀ x, HasLineDerivAt ℝ A (B x) x (axis j))
    (φ : 𝓢(Eucl d, Eucl q)) (x : Eucl d) :
    HasLineDerivAt ℝ (fun y => ⟪A y (φ y), φ y⟫)
      (2 * ⟪A x (fderiv ℝ φ x (axis j)), φ x⟫ + ⟪B x (φ x), φ x⟫) x (axis j) := by
  let c (t : ℝ) := x + t • axis j
  have hc : c 0 = x := by simp [c]
  have hφ : HasDerivAt (fun t => φ (c t)) (fderiv ℝ φ x (axis j)) 0 :=
    (φ.hasFDerivAt x).hasLineDerivAt _
  have hA : HasDerivAt (fun t => A (c t)) (B x) 0 := hd x
  have h := (hA.clm_apply hφ).inner ℝ hφ
  have hsym (u v : Eucl q) : ⟪A x u, v⟫ = ⟪u, A x v⟫ := (hs x).isSymmetric u v
  rw [hc, inner_add_left, hsym (φ x),
    ← real_inner_comm (φ x) (A x _)] at h
  rw [two_mul, add_assoc, add_comm ⟪A x (fderiv ℝ φ x (axis j)), φ x⟫ ⟪B x (φ x), φ x⟫]
  exact h

private theorem spatial_core (hs : ∀ x, IsSelfAdjoint (A x))
    (hd : ∀ x, HasLineDerivAt ℝ A (B x) x (axis j))
    (φ : 𝓢(Eucl d, Eucl q)) (hφ : HasCompactSupport φ) :
    2 * ⟪multiply A (weakD j (Hs.ofRealSchwartz 1 φ)), value (Hs.ofRealSchwartz 1 φ)⟫ +
      ⟪multiply B (value (Hs.ofRealSchwartz 1 φ)), value (Hs.ofRealSchwartz 1 φ)⟫ = 0 := by
  have hk : HasCompactSupport (fun y => ⟪A y (φ y), φ y⟫) :=
    hφ.mono (Function.support_subset_iff'.mpr fun x hx => by
      simp [Function.notMem_support.mp hx])
  have hc : Continuous (fun x => fderiv ℝ φ x (axis j)) :=
    ((φ.smooth 1).continuous_fderiv (by simp)).clm_apply continuous_const
  have hh : Continuous (fun x => 2 * ⟪A x (fderiv ℝ φ x (axis j)), φ x⟫ +
      ⟪B x (φ x), φ x⟫) :=
    (continuous_const.mul ((A.continuous.clm_apply hc).inner (𝕜 := ℝ) φ.continuous)).add
      ((B.continuous.clm_apply φ.continuous).inner (𝕜 := ℝ) φ.continuous)
  have he := (integral_compact_partial j hk hh (flux_derivative hs hd φ)).2
  let u := Hs.ofRealSchwartz 1 φ
  rw [L2.inner_def, L2.inner_def, ← integral_const_mul, ← integral_add
    ((L2.integrable_inner (𝕜 := ℝ) (multiply A (weakD j u)) (value u)).const_mul 2)
    (L2.integrable_inner (𝕜 := ℝ) (multiply B (value u)) (value u))]
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [multiply_ae A (weakD j u), multiply_ae B (value u),
    weakD_core j φ, value_core φ] with x h₁ h₂ h₃ h₄
  dsimp only [u] at h₁ h₂
  rw [h₁,h₂,h₃,h₄]

/-- The spatial part of the energy formula at every first-order slice. -/
theorem spatial_pairing (hs : ∀ x, IsSelfAdjoint (A x))
    (hd : ∀ x, HasLineDerivAt ℝ A (B x) x (axis j)) (u : H d q 1) :
    2 * ⟪multiply A (weakD j u), value u⟫ + ⟪multiply B (value u), value u⟫ = 0 := by
  let F (v : H d q 1) :=
    2 * ⟪multiply A (weakD j v), value v⟫ + ⟪multiply B (value v), value v⟫
  have hF : Continuous F :=
    (continuous_const.mul (((multiply A).continuous.comp (weakD j).continuous).inner (𝕜 := ℝ)
      value.continuous)).add (((multiply B).continuous.comp value.continuous).inner (𝕜 := ℝ)
      value.continuous)
  have hdense := Hs.dense_real_compact (d := d) (E := Eucl q) 1
  have hsub : (Hs.ofRealSchwartz 1) '' {φ | HasCompactSupport φ} ⊆ {v | F v = 0} := by
    rintro _ ⟨φ,hφ,rfl⟩
    exact spatial_core hs hd φ hφ
  exact closure_minimal hsub (isClosed_eq hF continuous_const) (hdense u)

end Curvature.Wave
