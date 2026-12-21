import Curvature.Alignment.MatrixRoots.Basic

/-!
# Inverse and density derivatives in the Frobenius norm

For `st:fm096-1:matrix-roots` first differentiate on the symmetric
subspace. Composition with a differentiable curve retains both
formulas when the derivative is taken within a time interval.
-/

open Filter Matrix Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Real Topology
noncomputable section

namespace Curvature.Alignment.MatrixRoots
open Einstein (Mat Sym symm symmetric)

variable {n : ℕ} {G : Sym n}
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

def includeL (n : ℕ) : Sym n →L[ℝ] Mat n := (selfAdjoint.submodule ℝ (Mat n)).subtypeL

theorem det_smooth (n : ℕ) : ContDiff ℝ ∞ (fun G : Sym n => (includeL n G).det) := by
  simp only [Matrix.det_apply']
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  exact ((RicciCoordinates.coord (σ i) i).contDiff.comp (includeL n).contDiff)

theorem inverse_smooth (n : ℕ) : ContDiffOn ℝ ∞ inverse (cone n) :=
  MatrixBounds.smooth_inverse (includeL n).contDiff.contDiffOn
    (fun _ h => (show Matrix.PosDef _ from h).det_pos.ne')

theorem density_smooth (n : ℕ) : ContDiffOn ℝ ∞ density (cone n) :=
  (det_smooth n).contDiffOn.sqrt fun _ h => (show Matrix.PosDef _ from h).det_pos.ne'

theorem inverse_differential (hG : G ∈ cone n) (H : Sym n) :
    fderiv ℝ inverse G H = -G.val⁻¹ * H.val * G.val⁻¹ := by
  have he := MatrixBounds.inverse_derivative (F := includeL n) (x := G)
    (includeL n).differentiableAt (show G.val.PosDef from hG).det_pos.ne' H
  rw [((includeL n).hasFDerivAt (x := G)).fderiv] at he
  exact he

private theorem density_factor {x : ℝ} (hx : 0 < x) (t : ℝ) :
    1 / (2 * √x) * (x * t) = 1/2 * √x * t := by
  have hs := Real.sqrt_pos.mpr hx
  calc
    _ = 1 / (2 * √x) * ((√x)^2 * t) := by rw [Real.sq_sqrt hx.le]
    _ = _ := by field_simp

theorem density_differential (hG : G ∈ cone n) (H : Sym n) :
    fderiv ℝ density G H = 1/2 * density G * (G.val⁻¹ * H.val).trace := by
  have hh : 0 < (includeL n G).det := (show G.val.PosDef from hG).det_pos
  have hd := DFunLike.congr_fun (fderiv_sqrt ((det_smooth n).differentiable (by simp) G)
    hh.ne') H
  have he := MatrixBounds.det_derivative (F := includeL n) (x := G)
    (includeL n).differentiableAt hh.ne' H
  rw [((includeL n).hasFDerivAt (x := G)).fderiv] at he
  refine hd.trans ?_
  rw [_root_.smul_apply,smul_eq_mul,he]
  exact density_factor hh _

theorem curve {J : Set ℝ} {t : ℝ} {g : ℝ → Sym n} {H : Sym n}
    (ht : g t ∈ cone n) (hd : HasDerivWithinAt g H J t) :
    HasDerivWithinAt (fun r => inverse (g r)) (-(g t).val⁻¹ * H.val * (g t).val⁻¹) J t ∧
    HasDerivWithinAt (fun r => density (g r))
      (1/2 * density (g t) * ((g t).val⁻¹ * H.val).trace) J t := by
  have h := (isOpen_cone n).mem_nhds ht
  rw [← inverse_differential ht H,← density_differential ht H]
  exact ⟨(((inverse_smooth n).contDiffAt h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt t hd,
    (((density_smooth n).contDiffAt h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt t hd⟩

end Curvature.Alignment.MatrixRoots
