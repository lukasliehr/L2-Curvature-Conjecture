import Curvature.Initial.RoundConnection
import Curvature.Initial.Coercivity.Setting.Length

/-!
# Round derivatives with a flat output space

For `st:fd094-2:round-jets`, keep the ambient connection correction
of `Initial.Coercivity.jet`. Only the input slots are acted on. The
operator bound on this action depends on the number of angular slots
and is independent of the dimension of the output.
-/

open Filter Set Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Exterior.RoundJets

open Angular (Sphere Space)
open Chart (Lin)
open Initial.Coercivity (radial symbol)
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}

abbrev Tensor (j : ℕ) := Space [×j]→L[ℝ] E

/-- Vector-output version of `Chart.slotAction`. -/
def action (j : ℕ) :
    Lin (Lin Space Space) (Lin (Tensor E j) (Tensor E j)) :=
  let P := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    ℝ (fun _ : Fin j => Space) (fun _ : Fin j => Space) E
  (P.linearDeriv (fun _ => ContinuousLinearMap.id ℝ Space)).comp
    (ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)))

variable {E}

theorem action_apply (L : Space →L[ℝ] Space) (A : Tensor E j) (v : Fin j → Space) :
    action E j L A v = ∑ i, A (Function.update v i (L (v i))) := by
  simp only [action, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply,
    sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change A (fun k => Function.update (fun _ : Fin j => ContinuousLinearMap.id ℝ Space) i L k (v k))
    = A _
  congr 1
  funext k
  exact Function.apply_update (fun t (f : Space →L[ℝ] Space) => f (v t))
    (fun _ => ContinuousLinearMap.id ℝ Space) i L k

private theorem update_le (L : Space →L[ℝ] Space) (A : Tensor E j) (v : Fin j → Space)
    (i : Fin j) :
    ‖A (Function.update v i (L (v i)))‖ ≤ ‖L‖ * ‖A‖ * ∏ k, ‖v k‖ := by
  have he : (fun k => ‖Function.update v i (L (v i)) k‖) =
      Function.update (fun k => ‖v k‖) i ‖L (v i)‖ := by
    funext k
    exact Function.apply_update (fun _ x => ‖x‖) v i (L (v i)) k
  refine (A.le_opNorm _).trans ?_
  rw [he,Finset.prod_update_of_mem (Finset.mem_univ _),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i) (fun k => ‖v k‖)]
  calc
    _ ≤ ‖A‖ * (‖L‖ * ‖v i‖ * ∏ k ∈ Finset.univ \ {i}, ‖v k‖) := by
      gcongr
      exact L.le_opNorm _
    _ = _ := by ring

theorem action_norm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) :
    ‖action E j‖ ≤ (j:ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun L =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A =>
      ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [action_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => update_le L A v i).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

def correction (x : Space) (A : Tensor E j) : Space →L[ℝ] Tensor E j :=
  ((action E j).flip A).comp (symbol x)

def uncurry (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => Space) E).symm

/-- Restrict the input slots to the tangent plane for the intrinsic tensor. -/
def angular (f : Sphere → E) : (j : ℕ) → Space → Tensor E j
  | 0 => (continuousMultilinearCurryFin0 ℝ Space E).symm ∘ (f ∘ radial)
  | j+1 => fun x => uncurry E j (fderiv ℝ (angular f j) x - correction x (angular f j x))

theorem angular_zero (f : Sphere → E) (p : Sphere) (v : Fin 0 → Space) :
    angular f 0 p.val v = f p := by
  simp only [angular,Function.comp_apply,Initial.Coercivity.radial_unit]
  rfl

theorem angular_step (f : Sphere → E) (j : ℕ) (x : Space) (v : Fin (j+1) → Space) :
    angular f (j+1) x v =
      fderiv ℝ (angular f j) x (v 0) (Fin.tail v) -
        ∑ i : Fin j, angular f j x
          (Function.update (Fin.tail v) i (⟪v 0,v i.succ⟫ • x)) := by
  change _ - action E j (symbol x (v 0)) (angular f j x) (Fin.tail v) = _
  rw [action_apply]
  rfl

theorem angular_first (f : Sphere → E) (x : Space) (v : Fin 1 → Space) :
    angular f 1 x v = fderiv ℝ (f ∘ radial) x (v 0) := by
  rw [angular_step,Finset.univ_eq_empty,Finset.sum_empty,sub_zero]
  rw [angular,LinearIsometryEquiv.comp_fderiv]
  rfl

theorem scalar (f : Sphere → ℝ) (j : ℕ) : angular f j = Initial.Coercivity.jet f j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    cases j with
    | zero =>
      funext x
      apply ContinuousMultilinearMap.ext
      intro v
      rw [angular_first,Initial.Coercivity.jet_first]
      rfl
    | succ j =>
      rw [angular,ih]
      rfl

end Curvature.Exterior.RoundJets
