import Curvature.Initial.Coercivity.Setting.Extension
import Curvature.Initial.CapArea.Inverse
import Curvature.Geometry.Covariant

/-!
# Round connection and iterated derivatives

Definition 59.1 (`st:initial-coercivity:setting`), part (N2).
For tangent vectors the ambient correction Γ(U,V) = ⟪U,V⟫ x
cancels the normal component of the derivative of a tangent field.
The usual slot corrections therefore compute intrinsic covariant
derivatives when all directions are tangent.
-/

open Filter Set Manifold
open scoped RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.Coercivity
open Angular (Sphere Space planeAt)
open CapArea (project)

theorem project_apply (w : Sphere) (v : Space) :
    (project w v).val = v - ⟪w.val,v⟫ • w.val := rfl

theorem project_le (w : Sphere) (v : Space) : ‖project w v‖ ≤ ‖v‖ := by
  change ‖(project w v).val‖ ≤ _
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [project_apply,norm_sub_sq_real,real_inner_smul_right,
    real_inner_comm w.val v,norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs,sq_abs]
  nlinarith [sq_nonneg ⟪v,w.val⟫]

def symbol (x : Space) : Space →L[ℝ] Space →L[ℝ] Space :=
  (ContinuousLinearMap.compL ℝ Space ℝ Space
    (ContinuousLinearMap.toSpanSingleton ℝ x)).comp (innerSL ℝ)

theorem symbol_apply (x u v : Space) : symbol x u v = ⟪u,v⟫ • x := rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set V} {w : Sphere} {x : V} {Y Z : V → Space}

theorem projected_pair {z : Space} (hz : ⟪w.val,z⟫ = 0) (v : Space) :
    ⟪(project w v).val,z⟫ = ⟪v,z⟫ := by
  rw [project_apply,inner_sub_left,real_inner_smul_left,hz,mul_zero,sub_zero]

theorem inner_deriv (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x) (a : V) :
    fderiv ℝ (fun y => ⟪Y y,Z y⟫) x a =
      ⟪Y x,fderiv ℝ Z x a⟫ + ⟪fderiv ℝ Y x a,Z x⟫ :=
  DFunLike.congr_fun (hY.hasFDerivAt.inner ℝ hZ.hasFDerivAt).fderiv a

theorem metric_compatible (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x)
    (hy : ⟪w.val,Y x⟫ = 0) (hz : ⟪w.val,Z x⟫ = 0) (a : V) :
    fderiv ℝ (fun y => ⟪Y y,Z y⟫) x a =
      ⟪(project w (fderiv ℝ Y x a)).val,Z x⟫ +
      ⟪Y x,(project w (fderiv ℝ Z x a)).val⟫ := by
  rw [projected_pair hz,real_inner_comm (project w _).val,projected_pair hy,
    inner_deriv hY hZ,real_inner_comm (Y x),add_comm]

theorem projected_derivative (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x)
    (hw : Y x = w.val) (hz : ∀ᶠ y in 𝓝 x, ⟪Y y,Z y⟫ = 0) (a : V) :
    (project w (fderiv ℝ Z x a)).val =
      fderiv ℝ Z x a + symbol w.val (fderiv ℝ Y x a) (Z x) := by
  have he : (fun y => ⟪Y y,Z y⟫) =ᶠ[𝓝 x] fun _ => (0:ℝ) := hz
  have hh := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) a
  rw [inner_deriv hY hZ,fderiv_const_apply,zero_apply] at hh
  have ho : ⟪w.val,fderiv ℝ Z x a⟫ = -⟪fderiv ℝ Y x a,Z x⟫ := by
    rw [← hw]
    exact eq_neg_of_add_eq_zero_left hh
  rw [project_apply,ho,neg_smul,sub_neg_eq_add,symbol_apply]

theorem torsion_free (hY : ContDiffAt ℝ 2 Y x) (w : Sphere) (a b : V) :
    project w (fderiv ℝ (fun y => fderiv ℝ Y y b) x a) =
      project w (fderiv ℝ (fun y => fderiv ℝ Y y a) x b) := by
  have hd := (hY.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he := hY.isSymmSndFDerivAt (by simp)
  rw [fderiv_clm_apply hd (differentiableAt_const b),
    fderiv_clm_apply hd (differentiableAt_const a)]
  simp [he.eq a b]

/-- Ambient extensions of the tensor fields, with the newest slot first. -/
def jet (F : Sphere → ℝ) : (m : ℕ) → Space → Space [×m]→L[ℝ] ℝ
  | 0 => fun x => (continuousMultilinearCurryFin0 ℝ Space ℝ).symm (ext F x)
  | 1 => fun x => (continuousMultilinearCurryFin1 ℝ Space ℝ).symm (fderiv ℝ (ext F) x)
  | n+2 => Chart.covDeriv symbol (jet F (n+1))

theorem jet_zero (F : Sphere → ℝ) (w : Sphere) (v : Fin 0 → Space) :
    jet F 0 w.val v = F w := by
  simp only [jet,ext_unit]
  rfl

theorem jet_first (F : Sphere → ℝ) (x : Space) (v : Fin 1 → Space) :
    jet F 1 x v = fderiv ℝ (ext F) x (v 0) := by
  rw [jet,continuousMultilinearCurryFin1_symm_apply]

theorem jet_step (F : Sphere → ℝ) (n : ℕ) (x : Space) (v : Fin (n+2) → Space) :
    jet F (n+2) x v = fderiv ℝ (jet F (n+1)) x (v 0) (Fin.tail v) -
      ∑ i : Fin (n+1), jet F (n+1) x
        (Function.update (Fin.tail v) i (⟪v 0,v i.succ⟫ • x)) := by
  rw [jet,Chart.covDeriv_apply]
  rfl

theorem jet_second {F : Sphere → ℝ} {x : Space} (hf : ContDiffAt ℝ 2 (ext F) x)
    (u v : Space) :
    jet F 2 x ![u,v] = fderiv ℝ (fderiv ℝ (ext F)) x u v -
      fderiv ℝ (ext F) x (⟪u,v⟫ • x) := by
  let L := (continuousMultilinearCurryFin1 ℝ Space ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he : fderiv ℝ (jet F 1) x = L.comp (fderiv ℝ (fderiv ℝ (ext F)) x) :=
    (L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [jet_step F 0,he,ContinuousLinearMap.comp_apply,Fin.sum_univ_one,jet_first,
    Function.update_self]
  rfl

end Curvature.Initial.Coercivity
