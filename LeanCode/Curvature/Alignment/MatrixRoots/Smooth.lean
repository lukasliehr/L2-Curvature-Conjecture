import Curvature.Alignment.MatrixRoots.Differential
import Curvature.Alignment.MatrixRoots.Sylvester
import Curvature.Geometry.LocalInverse

/-!
# Smooth positive square roots

For `st:fm096-1:matrix-roots` restrict the squaring polynomial to
the symmetric subspace. Its Sylvester derivative is invertible
at each positive matrix. The local inverse stays inside the cone,
where uniqueness identifies it with the chosen positive root.
-/

open Filter Matrix Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Real Topology
noncomputable section

namespace Curvature.Alignment.MatrixRoots
open Einstein (Mat Sym symm)
open Parabolic.Graph.Coefficient (project project_eq)
variable {n : ℕ} {S G : Sym n}
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 1024

def square (S : Sym n) := project n (S.val * S.val)

theorem square_val (S : Sym n) : (square S).val = S.val ^ 2 := by
  rw [square,← sq,project_eq ((symm S).pow 2)]

theorem square_root (hG : G ∈ cone n) : square (root G) = G :=
  Subtype.ext ((square_val _).trans (root_sq hG))

theorem square_smooth (n : ℕ) : ContDiff ℝ ∞ (square (n := n)) :=
  (project n).contDiff.comp ((includeL n).contDiff.mul (includeL n).contDiff)

theorem square_derivative (S X : Sym n) :
    (fderiv ℝ square S X).val = S.val * X.val + X.val * S.val := by
  have hd := (includeL n).hasFDerivAt (x := S)
  have he := DFunLike.congr_fun ((project n).hasFDerivAt.comp S (hd.mul' hd)).fderiv X
  refine (congrArg Subtype.val he).trans ?_
  apply project_eq
  change (S.val * X.val + X.val * S.val).IsSymm
  rw [Matrix.IsSymm,transpose_add,transpose_mul,transpose_mul,(symm S).eq,(symm X).eq,add_comm]

variable [NeZero n]

theorem square_lower (hs : S ∈ cone n) (X : Sym n) :
    2 * least S * ‖X‖ ≤ ‖fderiv ℝ square S X‖ := by
  change 2 * least S * ‖X.val‖ ≤ ‖(fderiv ℝ square S X).val‖
  rw [square_derivative]
  exact sylvester_lower hs _

theorem square_injective (hs : S ∈ cone n) : Function.Injective (fderiv ℝ square S) := by
  intro X Y h
  have he := square_lower hs (X-Y)
  rw [map_sub,h,sub_self,norm_zero] at he
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (nonpos_of_mul_nonpos_right he (mul_pos (by norm_num) (least_pos hs))))

def sylvester (hs : S ∈ cone n) : Sym n ≃L[ℝ] Sym n :=
  (LinearEquiv.ofInjectiveEndo (fderiv ℝ square S).toLinearMap
    (square_injective hs)).toContinuousLinearEquiv

theorem sylvester_apply (hs : S ∈ cone n) (X : Sym n) :
    (sylvester hs X).val = S.val * X.val + X.val * S.val :=
  square_derivative S X

local instance : NormedAddCommGroup (Sym n →L[ℝ] Sym n) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Sym n) (F := Sym n)

theorem sylvester_inverse_bound (hs : S ∈ cone n) :
    ‖(sylvester hs).symm.toContinuousLinearMap‖ ≤ (2 * least S)⁻¹ := by
  have hp := mul_pos (by norm_num : (0:ℝ) < 2) (least_pos hs)
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hp.le)
  intro Y
  rw [le_inv_mul_iff₀ hp]
  exact (square_lower hs ((sylvester hs).symm Y)).trans_eq
    (congrArg norm ((sylvester hs).apply_symm_apply Y))

theorem root_smooth (n : ℕ) [NeZero n] : ContDiffOn ℝ ∞ root (cone n) := by
  intro G hG
  have hs := root_pos hG
  obtain ⟨e,he,ha,ho,_,hi⟩ := smoothLocalInverse_of_injective (isOpen_cone n) hs
    (square_smooth n).contDiffOn (by simp) (square_injective hs)
  have ht : G ∈ e.target := by
    have hh := e.map_source ha
    rwa [he,square_root hG] at hh
  have hh : root =ᶠ[𝓝 G] e.symm := by
    filter_upwards [e.open_target.mem_nhds ht] with Y hY
    have hy := e.right_inv hY
    rw [he] at hy
    exact Subtype.ext (root_unique (G := Y) (ho (e.map_target hY))
      ((square_val _).symm.trans (congrArg Subtype.val hy))).symm
  exact ((hi.contDiffAt (e.open_target.mem_nhds ht)).congr_of_eventuallyEq hh).contDiffWithinAt

theorem invRoot_smooth (n : ℕ) [NeZero n] : ContDiffOn ℝ ∞ invRoot (cone n) :=
  (inverse_smooth n).comp (root_smooth n) (fun _ h => root_pos h)

end Curvature.Alignment.MatrixRoots
