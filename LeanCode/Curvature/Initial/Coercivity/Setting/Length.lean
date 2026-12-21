import Curvature.Initial.Coercivity.Setting.Round
import Curvature.Geometry.Current.Invariant
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Round tensor lengths and the spherical gradient

Definition 59.1 (`st:initial-coercivity:setting`). Sum the squares of
the entries in any orthonormal basis of the tangent plane. The
evaluation bound includes the empty tensor and all orders.
-/

open Filter Set Manifold
open scoped Real RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.Coercivity

open Angular (Sphere Space planeAt identifyPlane tangentIncl)
open CapArea (Frame frame)
variable {m : ℕ} {w : Sphere}

def angularD (F : Sphere → ℝ) (w : Sphere) : planeAt w →L[ℝ] ℝ :=
  (fderiv ℝ (ext F) w.val).comp (planeAt w).subtypeL

def gradient (F : Sphere → ℝ) (w : Sphere) : planeAt w :=
  (InnerProductSpace.toDual ℝ (planeAt w)).symm (angularD F w)

theorem gradient_pair (F : Sphere → ℝ) (w : Sphere) (v : planeAt w) :
    ⟪gradient F w,v⟫ = angularD F w v := InnerProductSpace.toDual_symm_apply

theorem angularD_eq {F : Sphere → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) 1 F)
    (w : Sphere) (v : TangentSpace (𝓡 2) w) :
    angularD F w (identifyPlane w v) = mfderiv (𝓡 2) 𝓘(ℝ,ℝ) F w v := by
  have ha := (ext_smooth hf w (by simp)).differentiableAt one_ne_zero
  have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ,Space) (Subtype.val : Sphere → Space) w :=
    (contMDiff_coe_sphere (m := 1) w).mdifferentiableAt one_ne_zero
  have he := mfderiv_comp_apply w ha.mdifferentiableAt hd v
  rw [mfderiv_eq_fderiv] at he
  rw [show ext F ∘ (Subtype.val : Sphere → Space) = F from funext (ext_unit F)] at he
  exact he.symm

def square (b : Frame w) (T : Space [×m]→L[ℝ] ℝ) :=
  ∑ a : Fin m → Fin 2, T (fun i => (b (a i)).val)^2

theorem square_nonneg (b : Frame w) (T : Space [×m]→L[ℝ] ℝ) : 0 ≤ square b T :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem square_succ (b : Frame w) (T : Space [×m+1]→L[ℝ] ℝ) :
    square b T = ∑ i, square b (T.curryLeft (b i).val) := by
  rw [square,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Fin 2)),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  let B := fun i => (b i).val
  change T (B ∘ Fin.cons i a)^2 = _
  rw [Fin.comp_cons]
  rfl

private def contract (T : Space [×m+1]→L[ℝ] ℝ) (v : Fin m → Space) :
    planeAt w →ₗ[ℝ] ℝ :=
  ((ContinuousMultilinearMap.apply ℝ _ ℝ v).comp T.curryLeft).toLinearMap.comp (planeAt w).subtype

theorem square_invariant (b c : Frame w) (T : Space [×m]→L[ℝ] ℝ) :
    square b T = square c T := by
  induction m with
  | zero =>
    rw [square,square,Fintype.sum_subsingleton _ Fin.elim0,Fintype.sum_subsingleton _ Fin.elim0]
    exact congrArg (fun v => T v ^ 2) (Subsingleton.elim _ _)
  | succ m ih =>
    rw [square_succ,square_succ]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ih (T.curryLeft (b i).val)) ?_
    unfold square
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    let L := contract (w := w) T (fun i => (c (a i)).val)
    have hh := congrArg (fun r : ℝ => r^2) (Current.mapLength_invariant b c L)
    simp only [Current.mapLength,Current.length_sq,Real.norm_eq_abs,sq_abs] at hh
    exact hh

theorem evaluation (b : Frame w) (T : Space [×m]→L[ℝ] ℝ) (v : Fin m → planeAt w) :
    |T (fun i => (v i).val)| ≤ √(square b T) * ∏ i, ‖v i‖ := by
  induction m with
  | zero =>
    rw [square,Fintype.sum_subsingleton _ Fin.elim0,Real.sqrt_sq_eq_abs,
      Finset.univ_eq_empty,Finset.prod_empty,mul_one]
    exact le_of_eq (congrArg (fun u => |T u|) (Subsingleton.elim _ _))
  | succ m ih =>
    let L := contract (w := w) T (fun i => (v i.succ).val)
    have he : T (fun i => (v i).val) = L (v 0) := by
      change _ = T (Fin.cons (v 0).val (fun i => (v i.succ).val))
      congr 1
      funext i
      exact Fin.cases rfl (fun j => rfl) i
    rw [he,← Real.norm_eq_abs,Fin.prod_univ_succ,mul_left_comm,mul_comm ‖v 0‖]
    refine (Current.norm_apply_le b L _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    apply le_of_sq_le_sq _ (by positivity)
    rw [Current.mapLength,Current.length_sq,mul_pow,Real.sq_sqrt (square_nonneg b T),
      square_succ,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := pow_le_pow_left₀ (abs_nonneg _) (ih (T.curryLeft (b i).val) (Fin.tail v)) 2
    rw [mul_pow,Real.sq_sqrt (square_nonneg _ _)] at hi
    rw [Real.norm_eq_abs]
    exact hi

def size (F : Sphere → ℝ) (m : ℕ) (w : Sphere) := √(square (frame w) (jet F m w.val))

theorem size_nonneg (F : Sphere → ℝ) (m : ℕ) (w : Sphere) : 0 ≤ size F m w := Real.sqrt_nonneg _

theorem size_frame (F : Sphere → ℝ) (m : ℕ) (b : Frame w) :
    size F m w = √(square b (jet F m w.val)) :=
  congrArg Real.sqrt (square_invariant _ _ _)

end Curvature.Initial.Coercivity
