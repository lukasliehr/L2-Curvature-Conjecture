import Curvature.Geometry.Covariant
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap

/-!
# Derivatives of vectors and tensors in a moving fibre

For `st:fd109-1:projection-derivatives`. A connection form over a set of parameters
differentiates vectors and covariant tensors in the direction of a parameter. The pullback of a
tensor by a moving linear map has the pulled back derivative, plus one term per slot with the
derivative of the map in that slot. The set may contain boundary points such as the time caps.
-/

open Function Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.FixedFace.Projection

open Chart (slotAction slotAction_apply)

variable {N E F : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}

/-- A connection form on the trivial bundle with fibre E over the parameters N. -/
abbrev Coefficients (N E : Type*) [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] := N → N →L[ℝ] E →L[ℝ] E

/-- The derivative of a moving vector in the direction X. -/
def vec (γ : Coefficients N E) (D : Set N) (Y : N → E) (x X : N) : E :=
  fderivWithin ℝ Y D x X + γ x X (Y x)

/-- The derivative of a covariant tensor in the direction X, by the product rule. -/
def ten (γ : Coefficients N E) (D : Set N) (T : N → E [×r]→L[ℝ] ℝ) (x X : N) :
    E [×r]→L[ℝ] ℝ :=
  fderivWithin ℝ T D x X - slotAction (E := E) r (γ x X) (T x)

/-- The pullback of a covariant tensor by a moving linear map. -/
def pull (Q : N → F →L[ℝ] E) (T : N → E [×r]→L[ℝ] ℝ) (x : N) : F [×r]→L[ℝ] ℝ :=
  (T x).compContinuousLinearMap fun _ => Q x

/-- The covariant derivative of a moving linear map between two fibres. -/
def mapDeriv (γ : Coefficients N E) (γ' : Coefficients N F) (D : Set N) (Q : N → F →L[ℝ] E)
    (x X : N) : F →L[ℝ] E :=
  fderivWithin ℝ Q D x X + (γ x X).comp (Q x) - (Q x).comp (γ' x X)

variable {γ : Coefficients N E} {γ' : Coefficients N F} {D : Set N} {x : N}
    {T T' : N → E [×r]→L[ℝ] ℝ} {Q : N → F →L[ℝ] E}

omit [NormedAddCommGroup N] [NormedSpace ℝ N] in
theorem pull_apply (Q : N → F →L[ℝ] E) (T : N → E [×r]→L[ℝ] ℝ) (x : N) (w : Fin r → F) :
    pull Q T x w = T x fun i => Q x (w i) := rfl

theorem ten_congr (h : EqOn T T' D) (hx : x ∈ D) (X : N) : ten γ D T x X = ten γ D T' x X := by
  rw [ten,ten,fderivWithin_congr h (h hx),h hx]

theorem vec_congr {Y Y' : N → E} (h : EqOn Y Y' D) (hx : x ∈ D) (X : N) :
    vec γ D Y x X = vec γ D Y' x X := by
  rw [vec,vec,fderivWithin_congr h (h hx),h hx]

/-- The product rule on moving vectors. -/
theorem ten_rule (hD : UniqueDiffWithinAt ℝ D x) (hT : DifferentiableWithinAt ℝ T D x)
    {Y : Fin r → N → E} (hY : ∀ i, DifferentiableWithinAt ℝ (Y i) D x) (X : N) :
    fderivWithin ℝ (fun y => T y fun i => Y i y) D x X = ten γ D T x X (fun i => Y i x) +
      ∑ i, T x (update (fun j => Y j x) i (vec γ D (Y i) x X)) := by
  rw [(hT.hasFDerivWithinAt.continuousMultilinearMap_apply
    fun i => (hY i).hasFDerivWithinAt).fderivWithin hD,ten,sub_apply,slotAction_apply]
  simp only [add_apply,sum_apply,ContinuousLinearMap.comp_apply,vec,
    ContinuousMultilinearMap.toContinuousLinearMap_apply,ContinuousMultilinearMap.apply_apply,
    ContinuousMultilinearMap.map_update_add,Finset.sum_add_distrib]
  ring

theorem pull_diff (hT : DifferentiableWithinAt ℝ T D x) (hQ : DifferentiableWithinAt ℝ Q D x) :
    DifferentiableWithinAt ℝ (pull Q T) D x :=
  hT.continuousMultilinearMapCompContinuousLinearMap fun _ => hQ

theorem eval_smooth (hT : ContDiffOn ℝ ∞ T D) {Y : Fin r → N → E}
    (hY : ∀ i, ContDiffOn ℝ ∞ (Y i) D) : ContDiffOn ℝ ∞ (fun y => T y fun i => Y i y) D := by
  let C := (ContinuousLinearMap.id ℝ (E [×r]→L[ℝ] ℝ)).continuousMultilinearMapOption
  have h : ContDiff ℝ ∞ (fun w : (E [×r]→L[ℝ] ℝ) × (Fin r → E) => C fun _ => w) :=
    C.contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id)
  exact h.comp_contDiffOn (hT.prodMk (contDiffOn_pi.mpr hY))

theorem pull_smooth (hT : ContDiffOn ℝ ∞ T D) (hQ : ContDiffOn ℝ ∞ Q D) :
    ContDiffOn ℝ ∞ (pull Q T) D := by
  let C := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    ℝ (fun _ : Fin r => F) (fun _ : Fin r => E) ℝ
  have hC := ContinuousMultilinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := fun _ : Fin r => F →L[ℝ] E)
    (F := (E [×r]→L[ℝ] ℝ) →L[ℝ] F [×r]→L[ℝ] ℝ) C
  have h : ContDiff ℝ ∞ (fun B : F →L[ℝ] E => C (fun _ => B)) :=
    hC.comp (contDiff_pi.mpr fun _ => contDiff_id)
  exact (h.comp_contDiffOn hQ).clm_apply hT

/-- The derivative of a moving vector which is the image of a fixed one. -/
theorem vec_map (hD : UniqueDiffWithinAt ℝ D x) (hQ : DifferentiableWithinAt ℝ Q D x) (X : N)
    (w : F) : vec γ D (fun y => Q y w) x X = mapDeriv γ γ' D Q x X w + Q x (γ' x X w) := by
  have h := (hQ.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const w x D)).fderivWithin hD
  rw [vec,h,mapDeriv]
  simp

/-- The derivative of a pullback has one error term per slot. -/
theorem ten_pull (hD : UniqueDiffWithinAt ℝ D x) (hT : DifferentiableWithinAt ℝ T D x)
    (hQ : DifferentiableWithinAt ℝ Q D x) (X : N) (w : Fin r → F) :
    ten γ' D (pull Q T) x X w = ten γ D T x X (fun i => Q x (w i)) +
      ∑ i, T x (update (fun j => Q x (w j)) i (mapDeriv γ γ' D Q x X (w i))) := by
  have h₁ := ten_rule (γ := γ') hD (pull_diff hT hQ) (Y := fun i _ => w i)
    (fun _ => differentiableWithinAt_const _) X
  have h₂ := ten_rule (γ := γ) hD hT (Y := fun i y => Q y (w i))
    (fun i => hQ.clm_apply (differentiableWithinAt_const _)) X
  have he (i : Fin r) : pull Q T x (update w i (γ' x X (w i))) =
      T x (update (fun j => Q x (w j)) i (Q x (γ' x X (w i)))) :=
    congrArg (T x) (funext fun j => apply_update (fun _ v => Q x v) w i _ j)
  have hv (i : Fin r) : vec γ' D (fun _ => w i) x X = γ' x X (w i) := by
    rw [vec,fderivWithin_const_apply,zero_apply,zero_add]
  simp only [hv,he] at h₁
  simp only [vec_map (γ' := γ') hD hQ,ContinuousMultilinearMap.map_update_add,
    Finset.sum_add_distrib] at h₂
  have h := h₁.symm.trans h₂
  linarith

/-- Precomposition of every slot with constant maps which commute with the connection. -/
theorem ten_const (hD : UniqueDiffWithinAt ℝ D x) (hT : DifferentiableWithinAt ℝ T D x)
    (P : Fin r → E →L[ℝ] E) (X : N) (hP : ∀ i v, γ x X (P i v) = P i (γ x X v)) :
    ten γ D (fun y => (T y).compContinuousLinearMap P) x X =
      (ten γ D T x X).compContinuousLinearMap P := by
  have hd : DifferentiableWithinAt ℝ (fun y => (T y).compContinuousLinearMap P) D x :=
    hT.continuousMultilinearMapCompContinuousLinearMap fun _ => differentiableWithinAt_const _
  refine ContinuousMultilinearMap.ext fun w => ?_
  have h₁ := ten_rule (γ := γ) hD hd (Y := fun i _ => w i)
    (fun _ => differentiableWithinAt_const _) X
  have h₂ := ten_rule (γ := γ) hD hT (Y := fun i _ => P i (w i))
    (fun _ => differentiableWithinAt_const _) X
  have hv (v : E) : vec γ D (fun _ => v) x X = γ x X v := by
    rw [vec,fderivWithin_const_apply,zero_apply,zero_add]
  have he (i : Fin r) : (T x).compContinuousLinearMap P (update w i (γ x X (w i))) =
      T x (update (fun j => P j (w j)) i (γ x X (P i (w i)))) := by
    rw [hP]
    exact congrArg (T x) (funext fun j => apply_update (fun j v => P j v) w i _ j)
  simp only [hv,he] at h₁
  simp only [hv] at h₂
  exact add_right_cancel (h₁.symm.trans h₂)

/-- Fixing the first slot at a parallel vector. -/
theorem ten_row {T : N → E [×r+1]→L[ℝ] ℝ} (hD : UniqueDiffWithinAt ℝ D x)
    (hT : DifferentiableWithinAt ℝ T D x) (e : E) (X : N) (he : γ x X e = 0) :
    ten γ D (fun y => (T y).curryLeft e) x X = (ten γ D T x X).curryLeft e := by
  let l := (ContinuousLinearMap.apply ℝ (E [×r]→L[ℝ] ℝ) e).comp
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r+1) => E)
      ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hd : DifferentiableWithinAt ℝ (fun y => (T y).curryLeft e) D x :=
    l.differentiableAt.comp_differentiableWithinAt x hT
  refine ContinuousMultilinearMap.ext fun w => ?_
  have h₁ := ten_rule (γ := γ) hD hd (Y := fun i _ => w i)
    (fun _ => differentiableWithinAt_const _) X
  have h₂ := ten_rule (γ := γ) hD hT (Y := fun i _ => (Fin.cons e w : Fin (r+1) → E) i)
    (fun _ => differentiableWithinAt_const _) X
  have hv (v : E) : vec γ D (fun _ => v) x X = γ x X v := by
    rw [vec,fderivWithin_const_apply,zero_apply,zero_add]
  simp only [hv,ContinuousMultilinearMap.curryLeft_apply] at h₁
  simp only [hv,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,he] at h₂
  rw [(T x).map_coord_zero 0 (update_self _ _ _),zero_add] at h₂
  have hc (i : Fin r) : (Fin.cons e (update w i (γ x X (w i))) : Fin (r+1) → E) =
      update (Fin.cons e w) i.succ (γ x X (w i)) := 
    Fin.cons_update (α := fun _ : Fin (r+1) => E) e w i _
  simp only [hc] at h₁
  exact add_right_cancel (h₁.symm.trans h₂)

end Curvature.Optical.FixedFace.Projection
