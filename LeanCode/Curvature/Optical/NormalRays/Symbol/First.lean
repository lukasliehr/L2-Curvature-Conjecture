import Curvature.Optical.NormalRays.Symbol.Smooth

/-!
# First derivatives of the normal symbol

For `st:fd031-1:symbol-derivatives` test the two gradients against
arbitrary directions. The spatial and momentum differentiations
of the positive root have different numerators.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.L2Operator RealInnerProductSpace Real
noncomputable section

namespace Curvature.Optical.NormalData

open Angular (Space)
open Parabolic (spatialDeriv)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 550000

def testMatrix (u v : Space) : Mat →L[ℝ] ℝ :=
  (innerSL ℝ u).comp ((ContinuousLinearMap.apply ℝ Space v).comp operator)

theorem testMatrix_apply (u v : Space) (A : Mat) : testMatrix u v A = bilinear A u v := rfl

theorem line (x v : Space) : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x

theorem line_inner {f : Space → Space} {x : Space} (hf : DifferentiableAt ℝ f x)
    (u v : Space) :
    HasDerivAt (fun r : ℝ => ⟪f (x + r • u),v⟫) ⟪fderiv ℝ f x u,v⟫ 0 := by
  have hd : HasDerivAt (fun r : ℝ => f (x + r • u)) (fderiv ℝ f x u) 0 :=
    hf.hasFDerivAt.hasLineDerivAt u
  simpa only [inner_zero_right,zero_add] using hd.inner ℝ (hasDerivAt_const (0:ℝ) v)

variable {B : NormalBounds} (D : NormalData B) (σ : Sign)
    {t : ℝ} (ht : t ∈ Icc 0 B.L) (x : Space) {p : Space} (hp : p ≠ 0)

local notation "Q₀" => D.Q (t,x)
local notation "dQ" => spatialDeriv D.Q (t,x)
local notation "r₀" => D.rho t x p

include ht hp

theorem rho_x (v : Space) :
    HasDerivAt (fun r : ℝ => D.rho t (x + r • v) p)
      (bilinear (dQ v) p p / (2 * r₀)) 0 := by
  have hd := (testMatrix p p).hasFDerivAt.comp_hasDerivAt 0 (along D.smooth_Q ht x v)
  have hh : HasDerivAt (fun r : ℝ => bilinear (D.Q (t,x + r • v)) p p)
      (bilinear (dQ v) p p) 0 := hd
  have he := hh.sqrt (by rw [zero_smul,add_zero]; exact (D.Q_pos ht x hp).ne')
  simp only [zero_smul,add_zero] at he
  exact he

theorem rho_p (v : Space) :
    HasDerivAt (fun r : ℝ => D.rho t x (p + r • v)) (bilinear Q₀ v p / r₀) 0 := by
  have hd := (line p v).inner ℝ ((op Q₀).hasFDerivAt.comp_hasDerivAt 0 (line p v))
  simp only [Function.comp_apply,zero_smul,add_zero] at hd
  have hh : HasDerivAt (fun r : ℝ => bilinear Q₀ (p + r • v) (p + r • v))
      (bilinear Q₀ p v + bilinear Q₀ v p) 0 := hd
  have he := hh.sqrt (by rw [zero_smul,add_zero]; exact (D.Q_pos ht x hp).ne')
  rw [zero_smul,add_zero,bilinear_symm (D.Q_symmetric ht x) p v] at he
  exact he.congr_deriv (by rw [rho]; ring)

theorem Hx_inner (v : Space) :
    ⟪D.Hx σ t x p,v⟫ = -σ.val * (bilinear (dQ v) p p / (2*r₀)) := by
  have h := (D.H_smooth σ ht x hp).differentiableAt (by simp)
  have hh : DifferentiableAt ℝ (fun y => D.H σ t y p) x :=
    h.comp x (f := fun y => (y,p)) (hasFDerivAt_prodMk_left x p).differentiableAt
  rw [Hx,inner_gradient_left]
  exact (hh.hasFDerivAt.hasLineDerivAt v).unique ((D.rho_x ht x hp v).const_mul (-σ.val))

theorem Hp_inner (v : Space) :
    ⟪D.Hp σ t x p,v⟫ = -σ.val * (bilinear Q₀ v p / r₀) := by
  have h := (D.H_smooth σ ht x hp).differentiableAt (by simp)
  have hh : DifferentiableAt ℝ (D.H σ t x) p :=
    h.comp p (hasFDerivAt_prodMk_right x p).differentiableAt
  rw [Hp,inner_gradient_left]
  exact (hh.hasFDerivAt.hasLineDerivAt v).unique ((D.rho_p ht x hp v).const_mul (-σ.val))

theorem Hp_formula : D.Hp σ t x p = (-σ.val / r₀) • op Q₀ p := by
  apply ext_inner_right ℝ
  intro v
  rw [D.Hp_inner σ ht x hp v,real_inner_smul_left,real_inner_comm v _,bilinear]
  ring

theorem euler : ⟪D.Hp σ t x p,p⟫ = D.H σ t x p := by
  have h : r₀ ^ 2 = bilinear Q₀ p p := Real.sq_sqrt (D.Q_pos ht x hp).le
  rw [D.Hp_inner σ ht x hp p,← h,H,sq,mul_div_cancel_right₀ _ (D.rho_pos ht x hp).ne']

end Curvature.Optical.NormalData
