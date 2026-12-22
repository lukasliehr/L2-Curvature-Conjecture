import Curvature.Exterior.RoundJets.Covariant
import Curvature.Exterior.RoundJets.Extension

/-!
# Differentiating the angular tensor with spatial parameters

The angular recursion is a first partial derivative and a fixed
bilinear correction. This realizes the mixed derivatives in
`st:fd094-2:round-jets` on an open product domain.
-/

open Filter Metric Set Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Exterior.RoundJets

open Angular (Sphere Space)
open Chart (Lin)
open Initial.Cap.Outer (Pair lift)
open Initial.Coercivity (symbol symbol_apply)
open Optical.JetProducts (jet)

set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Space × Sphere → E} {s : Set Pair} {x : Pair} {j : ℕ}

def joint (F : Space × Sphere → E) (j : ℕ) (x : Pair) : Tensor E j :=
  angular (fun p => F (x.1,p)) j x.2

theorem joint_zero (F : Space × Sphere → E) :
    joint F 0 = (continuousMultilinearCurryFin0 ℝ Space E).symm ∘ lift F := rfl

/-- Only the angular variable carries the round connection. -/
def coefficients : Lin Pair (Lin Space (Lin Space Space)) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => symbol x.2
    map_add' x y := by
      exact ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v =>
        smul_add ⟪u,v⟫ x.2 y.2
    map_smul' t x := by
      exact ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v =>
        smul_comm ⟪u,v⟫ t x.2 }

theorem coefficients_jets (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (Y : Space) (p : Sphere), jet m coefficients (Y,p.val) ≤ B := by
  obtain ⟨B,hB,h⟩ := Optical.JetProducts.compact isOpen_univ
    (isCompact_singleton.prod (isCompact_sphere (0:Space) 1) :
      IsCompact (({0} : Set Space) ×ˢ Sphere)) (subset_univ _)
        coefficients.contDiff.contDiffOn m
  refine ⟨B,hB,fun Y p => ?_⟩
  have he : (fun x : Pair => coefficients ((Y,0) + x)) = fun x : Pair => coefficients x := by
    funext x
    change symbol (0+x.2) = symbol x.2
    rw [zero_add]
  have ht := translate_jet (D := Pair) (E := Lin Space (Lin Space Space)) m
    (fun x => coefficients x) (Y,0) (0,p.val)
  rw [he,Prod.mk_add_mk,add_zero,zero_add] at ht
  exact ht.symm.le.trans (h _ ⟨rfl,p.property⟩)

def vertical (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Lin (Lin Pair E) (Lin Space E) :=
  (ContinuousLinearMap.compL ℝ Space Pair E).flip (ContinuousLinearMap.inr ℝ Space Space)

theorem vertical_le (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖vertical E‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖L (0,v)‖ ≤ _
  simpa only [one_mul,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg v)] using
    L.le_opNorm (0,v)

def correct (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) :
    Lin (Tensor E j) (Lin (Lin Space (Lin Space Space)) (Lin Space (Tensor E j))) :=
  (ContinuousLinearMap.compL ℝ Space (Space →L[ℝ] Space) (Tensor E j)).comp (action E j).flip

theorem correct_le (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) :
    ‖correct E j‖ ≤ (j:ℝ) := by
  unfold correct
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.opNorm_flip]
  exact (mul_le_mul (ContinuousLinearMap.norm_compL_le ..) (action_norm E j)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

def step (A : Pair → Tensor E j) : Pair → Tensor E (j+1) :=
  uncurry E j ∘ (vertical (Tensor E j) ∘ fderiv ℝ A -
    (fun x => correct E j (A x) (coefficients x)))

theorem joint_step (hd : DifferentiableAt ℝ (joint F j) x) :
    joint F (j+1) x = step (joint F j) x := by
  have he : fderiv ℝ (angular (fun p => F (x.1,p)) j) x.2 =
      vertical (Tensor E j) (fderiv ℝ (joint F j) x) :=
    (HasFDerivAt.comp (f := fun y => (x.1,y)) (g := joint F j) x.2
      hd.hasFDerivAt (hasFDerivAt_prodMk_right x.1 x.2)).fderiv
  unfold joint
  simp only [angular,he]
  rfl

theorem step_smooth {A : Pair → Tensor E j} (ha : ContDiffAt ℝ ∞ A x) :
    ContDiffAt ℝ ∞ (step A) x := by
  have hd := (vertical (Tensor E j)).contDiff.contDiffAt.comp x
    (ha.fderiv_right (m := ∞) (by simp))
  have hc := ((correct E j).contDiff.contDiffAt.comp x ha).clm_apply
    coefficients.contDiff.contDiffAt
  exact (uncurry E j).contDiff.contDiffAt.comp x (hd.sub hc)

theorem joint_smooth (ho : IsOpen s) (hf : ContDiffOn ℝ ∞ (lift F) s) (j : ℕ) :
    ContDiffOn ℝ ∞ (joint F j) s := by
  induction j with
  | zero =>
    rw [joint_zero]
    exact (continuousMultilinearCurryFin0 ℝ Space E).symm.contDiff.comp_contDiffOn hf
  | succ j ih =>
    refine (show ContDiffOn ℝ ∞ (step (joint F j)) s from ho.contDiffOn_iff.mpr fun x hx =>
      step_smooth (ih.contDiffAt (ho.mem_nhds hx))).congr ?_
    exact fun x hx => joint_step ((ih.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))

theorem joint_step_germ (ho : IsOpen s) (hf : ContDiffOn ℝ ∞ (lift F) s)
    (hx : x ∈ s) (j : ℕ) : joint F (j+1) =ᶠ[𝓝 x] step (joint F j) := by
  filter_upwards [ho.mem_nhds hx] with y hy
  exact joint_step (((joint_smooth ho hf j).contDiffAt (ho.mem_nhds hy)).differentiableAt
    (by simp))

end Curvature.Exterior.RoundJets
