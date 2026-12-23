import Curvature.Green.LogLapse.Basic
import Curvature.LeafInverse.Inverse
import Curvature.ReferenceLapse.HessianConstants

/-!
# Chart data and tolerances for the scalar Hessian

`st:fm172-1:hessian-data` and `st:fd154-3:hessian-tolerances`. The data consist of one global
chart, one global orthonormal frame and the bounds (D1) and (D3) in them. The radius `R` and the
second tolerance `β` only carry their numerical ranges. The tolerances are chosen after an
arbitrary admissible family of Euclidean constants, and they lie below the margin `γ₀` of the flat
inverse.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LeafHessian
open Elliptic.Flat (margin margin_pos)
open GlobalChart (metric)
open Harmonic (X volumeMeasure)
open LeafInverse (Frame fluxError)
open MetricWeights (Comparable matrix)
open ReferenceLapse (Admissible Mₚ admissible)

local notation "I" => 𝓘(ℝ,X)

/-- The numerical parameters `R_*, K_ℓ ≥ 1` and `0 < γ, β < 1/10`. -/
structure Parameters (R K γ β : ℝ) : Prop where
  radius : 1 ≤ R
  bound : 1 ≤ K
  tolerance : γ ∈ Ioo (0:ℝ) (1/10)
  second : β ∈ Ioo (0:ℝ) (1/10)

section Data

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    {g : BilinearField I M} (z : Diffeomorph I I M X ∞)

/-- The error `g⁻¹ - I` in the chart, as an operator on `ℝ³`. -/
def inverseError (g : BilinearField I M) (y : X) : X →L[ℝ] X :=
  euclideanOperator ((matrix (metric g z) y)⁻¹ - 1)

variable [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (F : Frame g) (hg : IsRiemannian I g)

/-- **Definition `st:fm172-1:hessian-data`.** The global chart `z` and the smooth global
orthonormal frame `F` satisfy the bounds (D1) and (D3). `LogLapse.R` is the length of the Ricci
tensor and `rotationSize` the square sum of all entries `g(∇_{e_i} e_j, e_m)`. -/
structure HessianData (R K γ β : ℝ) : Prop extends Parameters R K γ β where
  comparable : Comparable (metric g z) 2
  errors : eLpNorm (inverseError z g) ⊤ volume + eLpNorm (fluxError z g) ⊤ volume ≤
    ENNReal.ofReal γ
  bounds : eLpNorm (Green.LogLapse.R hg) 2 (volumeMeasure hg) +
      eLpNorm (F.rotationSize hg) 3 (volumeMeasure hg) +
        eLpNorm (F.rotationSize hg) 6 (volumeMeasure hg) ≤ ENNReal.ofReal K

namespace HessianData

variable {z F hg} {R K γ β : ℝ} (h : HessianData z F hg R K γ β)
include h

/-- The second error of (D1). -/
theorem flux_le : eLpNorm (fluxError z g) ⊤ volume ≤ ENNReal.ofReal γ :=
  le_add_self.trans h.errors

theorem inverse_le : eLpNorm (inverseError z g) ⊤ volume ≤ ENNReal.ofReal γ :=
  le_self_add.trans h.errors

theorem ricci : eLpNorm (Green.LogLapse.R hg) 2 (volumeMeasure hg) ≤ ENNReal.ofReal K :=
  (le_self_add.trans le_self_add).trans h.bounds

theorem rotation_three : eLpNorm (F.rotationSize hg) 3 (volumeMeasure hg) ≤ ENNReal.ofReal K :=
  (le_add_self.trans le_self_add).trans h.bounds

theorem rotation_six : eLpNorm (F.rotationSize hg) 6 (volumeMeasure hg) ≤ ENNReal.ofReal K :=
  le_add_self.trans h.bounds

end HessianData

end Data

section Tolerances

variable {M : ℝ → ℝ} {γ β : ℝ}

/-- **Definition `st:fd154-3:hessian-tolerances`.** The tolerances of an admissible family `M` of
Euclidean constants. The number `margin` is the threshold `γ₀` of the flat inverse. -/
structure Tolerances (M : ℝ → ℝ) (γ β : ℝ) : Prop where
  admissible : Admissible M
  first : γ ∈ Ioo (0:ℝ) (1/10)
  second : β ∈ Ioo (0:ℝ) (1/10)
  first_le : γ ≤ min margin (2 * max (M 2) (M (3/2)))⁻¹
  second_le : β ≤ (2 * max (max (M (3/2)) (M 2)) (max (M 3) (M (42/13))))⁻¹

/-- The tolerances exist for every admissible family, below any prescribed positive number. -/
theorem tolerances_exist (hM : Admissible M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ β, Tolerances M γ β ∧ γ ≤ δ ∧ β ≤ δ := by
  have h₂ : 0 < M 2 := zero_lt_one.trans_le (hM 2 (by simp [ReferenceLapse.hessianExponents])).1
  have h₃ : 0 < M (3/2) :=
    zero_lt_one.trans_le (hM (3/2) (by simp [ReferenceLapse.hessianExponents])).1
  have hγ : 0 < min margin (2 * max (M 2) (M (3/2)))⁻¹ :=
    lt_min margin_pos (inv_pos.mpr (mul_pos two_pos (lt_max_of_lt_left h₂)))
  have hβ : 0 < (2 * max (max (M (3/2)) (M 2)) (max (M 3) (M (42/13))))⁻¹ :=
    inv_pos.mpr (mul_pos two_pos (lt_max_of_lt_left (lt_max_of_lt_left h₃)))
  have h₀ : (0:ℝ) < min δ (1/20) := lt_min hδ (by norm_num)
  have hs : min δ (1/20) < 1/10 := (min_le_right _ _).trans_lt (by norm_num)
  exact ⟨_,_,⟨hM,⟨lt_min hγ h₀,(min_le_right _ _).trans_lt hs⟩,
    ⟨lt_min hβ h₀,(min_le_right _ _).trans_lt hs⟩,min_le_left _ _,min_le_left _ _⟩,
    (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_left _ _)⟩

/-- The numerical choice `M_p = 1 + √3 C_p` is admissible, so tolerances exist for it. -/
theorem numerical_tolerances : ∃ γ β, Tolerances Mₚ γ β :=
  let ⟨γ,β,h,_⟩ := tolerances_exist admissible one_pos
  ⟨γ,β,h⟩

namespace Tolerances

variable (h : Tolerances M γ β)
include h

theorem margin_le : γ ≤ margin := h.first_le.trans (min_le_left _ _)

/-- Each constant that enters the first tolerance satisfies `γ M_p ≤ 1/2`. -/
theorem first_mul {p : ℝ} (hp : p = 2 ∨ p = 3/2) : γ * M p ≤ 1/2 := by
  have hm : M p ≤ max (M 2) (M (3/2)) := by
    rcases hp with rfl | rfl
    exacts [le_max_left _ _,le_max_right _ _]
  have h₁ : 0 < M 2 :=
    zero_lt_one.trans_le (h.admissible 2 (by simp [ReferenceLapse.hessianExponents])).1
  have h₂ : 0 < 2 * max (M 2) (M (3/2)) := mul_pos two_pos (lt_max_of_lt_left h₁)
  have h₃ := (le_inv_comm₀ h.first.1 h₂).mp (h.first_le.trans (min_le_right _ _))
  have h₄ := mul_le_mul_of_nonneg_left (h₃.trans' (mul_le_mul_of_nonneg_left hm zero_le_two))
    h.first.1.le
  rw [mul_inv_cancel₀ h.first.1.ne'] at h₄
  linarith

/-- Each constant satisfies `β M_p ≤ 1/2`. -/
theorem second_mul {p : ℝ} (hp : p ∈ ReferenceLapse.hessianExponents) : β * M p ≤ 1/2 := by
  have hm : M p ≤ max (max (M (3/2)) (M 2)) (max (M 3) (M (42/13))) := by
    rcases hp with rfl | rfl | rfl | rfl <;> simp
  have h₁ : 0 < M p := zero_lt_one.trans_le (h.admissible p hp).1
  have h₂ : 0 < 2 * max (max (M (3/2)) (M 2)) (max (M 3) (M (42/13))) :=
    mul_pos two_pos (h₁.trans_le hm)
  have h₃ := (le_inv_comm₀ h.second.1 h₂).mp h.second_le
  have h₄ := mul_le_mul_of_nonneg_left (h₃.trans' (mul_le_mul_of_nonneg_left hm zero_le_two))
    h.second.1.le
  rw [mul_inv_cancel₀ h.second.1.ne'] at h₄
  linarith

end Tolerances

/-- For chart data at these tolerances the error of the flux matrix is at most `γ ≤ γ₀`. -/
theorem flux_margin {M : ℝ → ℝ} {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    {g : BilinearField I N} {z : Diffeomorph I I N X ∞} {F : Frame g} {hg : IsRiemannian I g}
    {R K : ℝ} (ht : Tolerances M γ β) (h : HessianData z F hg R K γ β) :
    eLpNorm (fluxError z g) ⊤ volume ≤ ENNReal.ofReal γ ∧ γ ≤ margin :=
  ⟨h.flux_le,ht.margin_le⟩

end Tolerances

end Curvature.LeafHessian
