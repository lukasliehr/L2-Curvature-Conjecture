import Curvature.Parabolic.Graph.Reduction.Basic
import Curvature.Parabolic.Graph.CoefficientMap

/-!
# Translating the horizontal and level variables

The Frobenius norm is precisely the Euclidean norm of the four
ordered matrix entries. The translation leaves all derivative
directions unchanged and moves the centre of the exterior disk to -h.
-/

open Filter Metric Set
open scoped ENNReal Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Graph.Reduction
open Coefficient (Source Output coeff J direction)
open Sobolev (directional)
set_option synthInstance.maxSize 512

theorem flatten_apply (u : Output) (ij : Fin 2 × Fin 2) :
    flatten u ij = u.fst.val ij.1 ij.2 := rfl

theorem flatten_norm (u : Output) : ‖flatten u‖ = ‖u.fst.val‖ := by
  simp only [PiLp.norm_eq_of_L2,Fintype.sum_prod_type,flatten_apply,
    Matrix.frobenius_norm_def,Real.rpow_two,Real.sqrt_eq_rpow]

theorem flatten_enorm (u : Output) : ‖flatten u‖ₑ + ‖scalar u‖ₑ = ‖u‖ₑ := by
  rw [← ofReal_norm,← ofReal_norm,← ofReal_norm,
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),flatten_norm,Coefficient.output_norm]
  rfl

theorem shift_eq (c : ℝ) (h : Plane) :
    shift c h = fun w => w + ((c,h,0) : Source) := by
  ext <;> simp [shift,add_comm]

theorem shift_smooth (c : ℝ) (h : Plane) : ContDiff ℝ ∞ (shift c h) := by
  rw [shift_eq]
  exact contDiff_id.add contDiff_const

theorem shift_derivative {f : Source → Output} (hf : ContDiff ℝ ∞ f)
    (c : ℝ) (h : Plane) (l : List Source) :
    directional l (f ∘ shift c h) = directional l f ∘ shift c h := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    funext w
    have hu : HasFDerivAt (shift c h) (ContinuousLinearMap.id ℝ Source) w := by
      rw [shift_eq]
      exact (hasFDerivAt_id (𝕜 := ℝ) w).add_const _
    rw [directional,ih]
    have hd := (Coefficient.directional_smooth hf l).differentiable (by simp) (shift c h w)
    exact DFunLike.congr_fun (hd.hasFDerivAt.comp w hu).fderiv v

variable {g k : Field} {r M ρ : ℝ} (hd : Data r g k)
include hd

theorem a_apply (c : ℝ) (h : Plane) (t : ℝ) (y : Plane) (z : Ambient) (i j : Fin 2) :
    a g k c h (t,y,z) (i,j) = leading g c t (y+h) (z 0) (Coefficients.slope z) i j :=
  congrArg (fun m : RicciCoordinates.Mat 2 => m i j)
    (Coefficient.substitution hd (shift c h (t,y,z))).1

theorem b_apply (c : ℝ) (h : Plane) (t : ℝ) (y : Plane) (z : Ambient) :
    b g k c h (t,y,z) = lower g k c t (y+h) (z 0) (Coefficients.slope z) :=
  (Coefficient.substitution hd (shift c h (t,y,z))).2

theorem a_norm (c : ℝ) (h : Plane) (t : ℝ) (y : Plane) (z : Ambient) :
    ‖a g k c h (t,y,z)‖ = ‖leading g c t (y+h) (z 0) (Coefficients.slope z)‖ :=
  (flatten_norm _).trans (congrArg norm (Coefficient.substitution hd (shift c h (t,y,z))).1)

theorem exterior (c : ℝ) (h : Plane) (t : ℝ) (y : Plane) (z : Ambient) (hy : r < ‖y - -h‖) :
    (∀ i j, a g k c h (t,y,z) (i,j) =
      (-((1+‖Coefficients.slope z‖^2)⁻¹ • Coefficient.square (Coefficients.slope z))) i j) ∧
    b g k c h (t,y,z) = Real.sqrt (1+‖Coefficients.slope z‖^2)-1 := by
  rw [sub_neg_eq_add] at hy
  have hw : r < ‖Coefficient.position (shift c h (t,y,z))‖ := by
    refine hy.trans_le (le_of_sq_le_sq ?_ (norm_nonneg _))
    rw [Coefficient.position_apply,point_norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have he := Coefficient.exterior hd hw
  exact ⟨fun i j => congrArg (fun m : RicciCoordinates.Mat 2 => m i j) he.1,he.2⟩

theorem data (c : ℝ) (h : Plane) :
    Coefficients.Data (a g k c h) (b g k c h) (-h) r := by
  have hs := (Coefficient.composition_smooth hd).comp (shift_smooth c h)
  refine ⟨hd.pos,flatten.contDiff.comp hs,scalar.contDiff.comp hs,?_,?_,?_⟩
  · intro w i j
    exact (Einstein.symm (coeff (J g k (shift c h w))).fst).apply j i
  · intro t y z t' y' z' hy hy' hz
    obtain ⟨ha,hb⟩ := exterior hd c h t y z hy
    obtain ⟨ha',hb'⟩ := exterior hd c h t' y' z' hy'
    rw [hz] at ha hb
    exact ⟨PiLp.ext fun ij => (ha ij.1 ij.2).trans (ha' ij.1 ij.2).symm,hb.trans hb'.symm⟩
  · intro t y z hy hz
    obtain ⟨ha,hb⟩ := exterior hd c h t y z hy
    refine ⟨PiLp.ext fun ij => (ha ij.1 ij.2).trans ?_,hb.trans ?_⟩
    · simp [hz,Coefficient.square]
    · simp [hz]

theorem gamma_le (hg : deviation g ≤ 1/4) (hm : size 6 g k ≤ M)
    (hρ : 0 ≤ ρ) (c : ℝ) (h : Plane) :
    Coefficients.Γ (a g k c h) (b g k c h) ρ ≤ ENNReal.ofReal (Coefficient.cost 5 ρ M) := by
  refine le_trans ?_ (Coefficient.uniform (n := 5) hd hg hm hρ)
  have hc := Coefficient.composition_smooth hd
  have hs := hc.comp (shift_smooth c h)
  unfold Coefficients.Γ Coefficient.seminorm
  refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun u _ =>
    Finset.sum_le_sum fun v _ => iSup_le fun s => iSup_le fun _ =>
    iSup_le fun y => iSup_le fun z => iSup_le fun hz => ?_
  have hp := (Coefficient.direction_bound (shift c h (s,y,z))).trans hz
  refine le_iSup₂_of_le (shift c h (s,y,z)) hp ?_
  let l := Coefficients.axes t u v
  let w := (s,y,z)
  have he := congrFun (shift_derivative hc c h l) w
  have ha : directional l (a g k c h) w = flatten (directional l (coeff ∘ J g k) (shift c h w)) :=
    (congrFun (Coefficient.directional_post flatten hs l) w).trans (congrArg flatten he)
  have hb : directional l (b g k c h) w = scalar (directional l (coeff ∘ J g k) (shift c h w)) :=
    (congrFun (Coefficient.directional_post scalar hs l) w).trans (congrArg scalar he)
  rw [ha,hb,flatten_enorm]

end Curvature.Parabolic.Graph.Reduction
