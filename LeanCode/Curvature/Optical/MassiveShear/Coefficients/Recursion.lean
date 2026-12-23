import Curvature.Exterior.RoundJets.Components
import Curvature.Optical.MassiveShear.Coefficients.Angles
import Curvature.Parabolic.Graph.CoefficientMap.Words

/-!
# The angular recursion for the round derivatives in a frame

For `st:fd116-1:coefficients`. Let `c_j` be the components of the `j`-th round derivative of a
function on `ℝ³ × 𝕊²` in the frame `(a₁,a₂)`. A coordinate derivative of `c_j` is a combination of
`c_{j+1}` and `c_j` with coefficients which are smooth in the angle. The normal parts of the
derivatives of the frame cancel the correction terms of the round connection.
-/

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open Exterior.RoundJets (joint joint_step joint_smooth step step_apply mixed length)
open Initial.Cap.Outer (Pair)
open Sharp (X)
open Sobolev (axis directional coordinateDirections)

/-- Components of a tensor with `j` angular slots. -/
abbrev Slots (j : ℕ) := (Fin j → Fin 2) → ℝ

private def consL (j : ℕ) (m : Fin 2) : (Slots j × Slots (j+1)) →L[ℝ] Slots j :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c a => c.2 (Fin.cons m a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def updL (j : ℕ) (k : Fin j) (l m : Fin 2) : (Slots j × Slots (j+1)) →L[ℝ] Slots j :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c a => if a k = l then c.1 (Function.update a k m) else 0
      map_add' := fun c c' => by
        funext a
        by_cases h : a k = l <;> simp [h]
      map_smul' := fun r c => by
        funext a
        by_cases h : a k = l <;> simp [h] }

namespace Patch

variable (P : Patch) (F : Space × Sphere → ℝ)

/-- The components of the `j`-th round derivative at a position and an angle. -/
def comps (j : ℕ) (q : Space × X) : Slots j :=
  fun a => joint F j (q.1,P.dir q.2) fun k => P.e (a k) q.2

/-- The coefficients of the recursion. -/
def stepL (j : ℕ) (i : Fin 2) (ϑ : X) : (Slots j × Slots (j+1)) →L[ℝ] Slots j :=
  ∑ m, ⟪fderiv ℝ P.dir ϑ (axis i),P.e m ϑ⟫ • consL j m +
    ∑ k, ∑ l, ∑ m, ⟪fderiv ℝ (P.e l) ϑ (axis i),P.e m ϑ⟫ • updL j k l m

theorem stepL_apply (j : ℕ) (i : Fin 2) (ϑ : X) (c : Slots j × Slots (j+1)) (a : Fin j → Fin 2) :
    P.stepL j i ϑ c a = ∑ m, ⟪fderiv ℝ P.dir ϑ (axis i),P.e m ϑ⟫ * c.2 (Fin.cons m a) +
      ∑ k, ∑ m, ⟪fderiv ℝ (P.e (a k)) ϑ (axis i),P.e m ϑ⟫ * c.1 (Function.update a k m) := by
  have h₁ (m : Fin 2) : consL j m c a = c.2 (Fin.cons m a) := rfl
  have h₂ (k : Fin j) (l m : Fin 2) : updL j k l m c a =
      if a k = l then c.1 (Function.update a k m) else 0 := rfl
  simp only [stepL,add_apply,_root_.sum_apply,smul_apply,Pi.add_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,h₁,h₂]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => by simp

theorem stepL_smooth (j : ℕ) (i : Fin 2) : ContDiffOn ℝ ∞ (P.stepL j i) P.W := by
  have hd {f : X → Space} (hf : ContDiffOn ℝ ∞ f P.W) :
      ContDiffOn ℝ ∞ (fun ϑ => fderiv ℝ f ϑ (axis i)) P.W :=
    (hf.fderiv_of_isOpen P.isOpen (by simp)).clm_apply contDiffOn_const
  exact (ContDiffOn.sum fun m _ => ((hd P.dir_smooth).inner ℝ (P.e_smooth m)).smul
    contDiffOn_const).add (ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
      ContDiffOn.sum fun m _ => ((hd (P.e_smooth l)).inner ℝ (P.e_smooth m)).smul contDiffOn_const)

variable {F} (hF : ContDiffOn ℝ ∞ (Initial.Cap.Outer.lift F) (univ ×ˢ ({0} : Set Space)ᶜ)) {ϑ : X}

/-- The points of the sphere in the domain of the extension. -/
theorem mem_pair (x : Space) (ϑ : X) :
    ((x,P.dir ϑ) : Pair) ∈ (univ : Set Space) ×ˢ ({0} : Set Space)ᶜ :=
  ⟨mem_univ _,ne_zero_of_mem_unit_sphere (P.ang ϑ)⟩

private theorem open_pair : IsOpen ((univ : Set Space) ×ˢ ({0} : Set Space)ᶜ) :=
  isOpen_univ.prod isClosed_singleton.isOpen_compl

private theorem hasFDerivAt_of (hϑ : ϑ ∈ P.W) {f : X → Space} (hf : ContDiffOn ℝ ∞ f P.W)
    (x : Space) : HasFDerivAt (fun q : Space × X => f q.2)
      ((fderiv ℝ f ϑ).comp (.snd ℝ Space X)) (x,ϑ) :=
  HasFDerivAt.comp (g := f) (f := Prod.snd) (x,ϑ)
    ((hf.contDiffAt (P.isOpen.mem_nhds hϑ)).differentiableAt (by simp)).hasFDerivAt hasFDerivAt_snd

/-- The angular derivative of `⟪a_l,ω⟫ = 0`. -/
private theorem e_dir_deriv (hϑ : ϑ ∈ P.W) (l : Fin 2) (v : X) :
    ⟪fderiv ℝ (P.e l) ϑ v,P.dir ϑ⟫ = -⟪fderiv ℝ P.dir ϑ v,P.e l ϑ⟫ := by
  have h₁ := (((P.e_smooth l).contDiffAt (P.isOpen.mem_nhds hϑ)).differentiableAt
    (by simp)).hasFDerivAt
  have h₂ := ((P.dir_smooth.contDiffAt (P.isOpen.mem_nhds hϑ)).differentiableAt
    (by simp)).hasFDerivAt
  have h₃ := (h₁.inner ℝ h₂).unique ((hasFDerivAt_const (0:ℝ) ϑ).congr_of_eventuallyEq
    (.of_forall fun η => P.e_dir η l))
  have h₄ := DFunLike.congr_fun h₃ v
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply,zero_apply] at h₄
  rw [real_inner_comm (fderiv ℝ P.dir ϑ v) (P.e l ϑ)] at h₄
  linarith

private theorem dir_deriv (hϑ : ϑ ∈ P.W) (v : X) : ⟪fderiv ℝ P.dir ϑ v,P.dir ϑ⟫ = 0 := by
  have h₂ := ((P.dir_smooth.contDiffAt (P.isOpen.mem_nhds hϑ)).differentiableAt
    (by simp)).hasFDerivAt
  have h₃ := (h₂.inner ℝ h₂).unique ((hasFDerivAt_const (1:ℝ) ϑ).congr_of_eventuallyEq
    (.of_forall fun η => P.dir_unit η))
  have h₄ := DFunLike.congr_fun h₃ v
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply,zero_apply] at h₄
  rw [real_inner_comm (fderiv ℝ P.dir ϑ v) (P.dir ϑ)] at h₄
  linarith

include hF

theorem comps_smooth (j : ℕ) (x : Space) (hϑ : ϑ ∈ P.W) :
    ContDiffAt ℝ ∞ (P.comps F j) (x,ϑ) := by
  refine contDiffAt_pi.mpr fun a => ?_
  have h₁ : ContDiffAt ℝ ∞ (fun q : Space × X => joint F j (q.1,P.dir q.2)) (x,ϑ) :=
    ((joint_smooth open_pair hF j).contDiffAt (open_pair.mem_nhds (P.mem_pair x ϑ))).comp (x,ϑ)
      (contDiffAt_fst.prodMk ((P.dir_smooth.contDiffAt (P.isOpen.mem_nhds hϑ)).comp (x,ϑ)
        contDiffAt_snd))
  have h₂ : ContDiffAt ℝ ∞ (fun q : Space × X => fun k : Fin j => P.e (a k) q.2) (x,ϑ) :=
    contDiffAt_pi.mpr fun k => ((P.e_smooth (a k)).contDiffAt (P.isOpen.mem_nhds hϑ)).comp (x,ϑ)
      contDiffAt_snd
  exact ((ContinuousLinearMap.id ℝ (Space [×j]→L[ℝ] ℝ)).analyticAt_uncurry_of_multilinear
    (x := (joint F j (x,P.dir ϑ),fun k : Fin j => P.e (a k) ϑ))).contDiffAt.comp (x,ϑ)
      (h₁.prodMk h₂)

/-- The recursion for the coordinate derivatives of the components. -/
theorem comps_step (j : ℕ) (x : Space) (hϑ : ϑ ∈ P.W) (i : Fin 2) :
    fderiv ℝ (P.comps F j) (x,ϑ) (0,axis i) =
      P.stepL j i ϑ (P.comps F j (x,ϑ),P.comps F (j+1) (x,ϑ)) := by
  funext a
  rw [stepL_apply]
  set v : Space := fderiv ℝ P.dir ϑ (axis i) with hv
  let A := joint F j (x,P.dir ϑ)
  let E : Fin j → Space := fun k => P.e (a k) ϑ
  have hj := ((joint_smooth open_pair hF j).contDiffAt (open_pair.mem_nhds (P.mem_pair x ϑ)))
  have hj' := (hj.differentiableAt (by simp)).hasFDerivAt
  have h₁ : HasFDerivAt (fun q : Space × X => joint F j (q.1,P.dir q.2))
      ((fderiv ℝ (joint F j) (x,P.dir ϑ)).comp ((ContinuousLinearMap.fst ℝ Space X).prod
        ((fderiv ℝ P.dir ϑ).comp (.snd ℝ Space X)))) (x,ϑ) :=
    HasFDerivAt.comp (g := joint F j) (f := fun q : Space × X => (q.1,P.dir q.2)) (x,ϑ) hj'
      (hasFDerivAt_fst.prodMk (P.hasFDerivAt_of hϑ P.dir_smooth x))
  have h₂ := h₁.continuousMultilinearMap_apply (g := fun k q => P.e (a k) q.2)
    fun k => P.hasFDerivAt_of hϑ (P.e_smooth (a k)) x
  have h₃ : fderiv ℝ (P.comps F j) (x,ϑ) (0,axis i) a =
      fderiv ℝ (joint F j) (x,P.dir ϑ) (0,v) E +
        ∑ k, A (Function.update E k (fderiv ℝ (P.e (a k)) ϑ (axis i))) := by
    have h₄ := hasFDerivAt_pi'.mp
      ((P.comps_smooth hF j x hϑ).differentiableAt (by simp)).hasFDerivAt a
    have h₅ := DFunLike.congr_fun (h₄.unique h₂) ((0:Space),axis i)
    refine h₅.trans ?_
    simp only [add_apply,_root_.sum_apply,ContinuousLinearMap.comp_apply]
    rfl
  have h₄ : fderiv ℝ (joint F j) (x,P.dir ϑ) (0,v) E = joint F (j+1) (x,P.dir ϑ) (Fin.cons v E) +
      ∑ k, A (Function.update E k (⟪v,E k⟫ • P.dir ϑ)) := by
    rw [joint_step (hj.differentiableAt (by simp)),step_apply]
    exact (sub_add_cancel _ _).symm
  have h₅ : joint F (j+1) (x,P.dir ϑ) (Fin.cons v E) =
      ∑ m, ⟪v,P.e m ϑ⟫ * P.comps F (j+1) (x,ϑ) (Fin.cons m a) := by
    have h₆ : ∑ m, ⟪v,P.e m ϑ⟫ • P.e m ϑ = v := by
      have h := P.expand ϑ v
      rwa [P.dir_deriv hϑ,zero_smul,zero_add] at h
    change (joint F (j+1) (x,P.dir ϑ)).curryLeft v E = _
    conv_lhs => rw [← h₆]
    rw [map_sum,_root_.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul,smul_apply,smul_eq_mul]
    refine congrArg (⟪v,P.e m ϑ⟫ * ·) (congrArg (joint F (j+1) (x,P.dir ϑ)) (funext fun k => ?_))
    exact Fin.cases rfl (fun _ => rfl) k
  have h₆ (k : Fin j) : A (Function.update E k (⟪v,E k⟫ • P.dir ϑ)) +
      A (Function.update E k (fderiv ℝ (P.e (a k)) ϑ (axis i))) =
        ∑ m, ⟪fderiv ℝ (P.e (a k)) ϑ (axis i),P.e m ϑ⟫ *
          P.comps F j (x,ϑ) (Function.update a k m) := by
    rw [← ContinuousMultilinearMap.map_update_add]
    have h₇ : ⟪v,E k⟫ • P.dir ϑ + fderiv ℝ (P.e (a k)) ϑ (axis i) =
        ∑ m, ⟪fderiv ℝ (P.e (a k)) ϑ (axis i),P.e m ϑ⟫ • P.e m ϑ := by
      have h := P.expand ϑ (fderiv ℝ (P.e (a k)) ϑ (axis i))
      rw [P.e_dir_deriv hϑ,neg_smul] at h
      nth_rw 1 [← h]
      exact add_neg_cancel_left _ _
    rw [h₇]
    change A.toContinuousLinearMap E k _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul,smul_eq_mul]
    refine congrArg (⟪fderiv ℝ (P.e (a k)) ϑ (axis i),P.e m ϑ⟫ * ·)
      (congrArg A (funext fun k' => ?_))
    by_cases hk : k' = k
    · subst hk
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hk]
      rfl
  rw [h₃,h₄,h₅,add_assoc,← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => h₆ k)

/-- The Cartesian partial derivatives of the components are bounded by the square sums of the mixed
derivatives. -/
theorem comps_partial (j : ℕ) (x : Space) (ϑ : X) (γ : Sobolev.MultiIndex 3) :
    ‖directional (coordinateDirections γ) (fun y => P.comps F j (y,ϑ)) x‖ ≤
      length (P.a (P.ang ϑ)) (mixed F γ j x (P.ang ϑ)) := by
  let L : (Space [×j]→L[ℝ] ℝ) →L[ℝ] Slots j :=
    ContinuousLinearMap.pi fun a : Fin j → Fin 2 =>
      ContinuousMultilinearMap.apply ℝ _ ℝ fun k => P.e (a k) ϑ
  have hs : ContDiff ℝ ∞ fun y => joint F j (y,P.dir ϑ) := contDiffOn_univ.mp
    ((joint_smooth open_pair hF j).comp (contDiffOn_id.prodMk contDiffOn_const)
      fun y _ => P.mem_pair y ϑ)
  have h₁ := congrFun (Parabolic.Graph.Coefficient.directional_post L hs
    (coordinateDirections γ)) x
  have h₂ : (fun y => P.comps F j (y,ϑ)) = L ∘ fun y => joint F j (y,P.dir ϑ) := rfl
  rw [h₂,h₁]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun a => ?_
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun a : Fin j → Fin 2 =>
    ‖mixed F γ j x (P.ang ϑ) fun i => (P.a (P.ang ϑ) (a i)).val‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)

end Patch
end Curvature.Optical.MassiveShear
