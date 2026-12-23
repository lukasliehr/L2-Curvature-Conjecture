import Curvature.Optical.AngularGeometry.Commutator
import Curvature.Optical.AngularGeometry.Riemann

/-!
# The Ricci identity for covariant tensors in a chart

For `st:a19-massive-shear:commutators`. The curvature acts on a covariant tensor of any rank with
a minus sign in every slot. The slot operations of the connection form an antirepresentation, and
the terms with two different slots cancel. The array of first derivatives carries the derivative
in its first slot.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Chart (Form Lin slotAction slotAction_apply)
open Function (update)

section Slots
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℕ}

private theorem twice (A B : V →L[ℝ] V) (F : V [×r]→L[ℝ] ℝ) (m : Fin r → V) :
    slotAction (E := V) r A (slotAction (E := V) r B F) m =
      ∑ i, F (update m i (B (A (m i)))) +
        ∑ i, ∑ j, if j = i then 0 else F (update (update m i (A (m i))) j (B (m j))) := by
  rw [slotAction_apply,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (j : Fin r) : F (update (update m i (A (m i))) j (B (update m i (A (m i)) j))) =
      (if j = i then F (update m i (B (A (m i)))) else 0) +
        if j = i then 0 else F (update (update m i (A (m i))) j (B (m j))) := by
    by_cases hj : j = i
    · subst hj
      simp only [if_true,add_zero,Function.update_self,Function.update_idem]
    · simp only [if_neg hj,zero_add,Function.update_of_ne hj]
  rw [slotAction_apply,Finset.sum_congr rfl fun j _ => h j,Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ i,if_pos (Finset.mem_univ i)]

/-- The commutator of two slot operations. -/
theorem slot_bracket (A B : V →L[ℝ] V) (F : V [×r]→L[ℝ] ℝ) :
    slotAction (E := V) r A (slotAction (E := V) r B F) -
      slotAction (E := V) r B (slotAction (E := V) r A F) =
        slotAction (E := V) r (B.comp A - A.comp B) F := by
  ext m
  change slotAction (E := V) r A _ m - slotAction (E := V) r B _ m = _
  have h : (∑ i, ∑ j, if j = i then 0 else F (update (update m i (A (m i))) j (B (m j)))) =
      ∑ i, ∑ j, if j = i then 0 else F (update (update m i (B (m i))) j (A (m j))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : i = j
    · rw [if_pos hj,if_pos hj.symm]
    · rw [if_neg hj,if_neg (Ne.symm hj),Function.update_comm (Ne.symm hj)]
  rw [twice,twice,h,slotAction_apply,add_sub_add_right_eq_sub,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (F.map_update_sub m i _ _).symm

end Slots

namespace LocalMetric

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {P : LocalMetric V Θ} {q : V × Θ} {r : ℕ}
    {F : V × Θ → V [×r]→L[ℝ] ℝ}

omit [CompleteSpace V] in
/-- The second derivative `(∇²F)(X,Z)`, where the derivative along `Z` is taken first. -/
def second (P : LocalMetric V Θ) (F : V × Θ → V [×r]→L[ℝ] ℝ) (q : V × Θ) (X Z : V) :
    V [×r]→L[ℝ] ℝ := P.covT (fun w => P.covT F w Z) q X - P.covT F q (P.Γ q.1 X Z)

/-- The Ricci identity `∇²F(X,Z) - ∇²F(Z,X) = -∑_i F(…,R(X,Z)·,…)_i`. -/
theorem second_sub (hF : P.Smooth F) (hq : q ∈ P.R) (X Z : V) :
    P.second F q X Z - P.second F q Z X = -slotAction (E := V) r (P.Rop q.1 X Z) (F q) := by
  have hG : P.Smooth (fun q => P.Γ q.1) := .lift P.smooth_Γ
  have h (X Z : V) : P.covT (fun w => P.covT F w Z) q X = P.D (P.D F) q X Z -
      (slotAction (E := V) r (fderivWithin ℝ P.Γ P.S q.1 X Z) (F q) +
        slotAction (E := V) r (P.Γ q.1 Z) (P.D F q X)) -
      (slotAction (E := V) r (P.Γ q.1 X) (P.D F q Z) -
        slotAction (E := V) r (P.Γ q.1 X) (slotAction (E := V) r (P.Γ q.1 Z) (F q))) := by
    have hs : P.Smooth (fun w => slotAction (E := V) r (P.Γ w.1 Z)) := (hG.at Z).clm _
    have hd := Patch.D_apply (P := P.toPatch) hs hF hq X
    have hm := Patch.D_map (P := P.toPatch) (G := (V [×r]→L[ℝ] ℝ) →L[ℝ] V [×r]→L[ℝ] ℝ)
      (slotAction (E := V) r) (hG.at Z) hq
    rw [hm,ContinuousLinearMap.comp_apply,Patch.D_at hG hq] at hd
    rw [← map_sub]
    change P.toPatch.D (fun w => P.toPatch.D F w Z - slotAction (E := V) r (P.Γ w.1 Z) (F w)) q X -
      slotAction (E := V) r (P.Γ q.1 X) _ = _
    rw [Patch.D_sub (hF.D.at Z) (hs.apply hF) hq,sub_apply,hd,Patch.D_at hF.D hq]
    rfl
  have hR : P.Rop q.1 X Z = fderivWithin ℝ P.Γ P.S q.1 X Z - fderivWithin ℝ P.Γ P.S q.1 Z X -
      ((P.Γ q.1 Z).comp (P.Γ q.1 X) - (P.Γ q.1 X).comp (P.Γ q.1 Z)) := by
    ext Y
    rw [Rop_apply]
    change _ = fderivWithin ℝ P.Γ P.S q.1 X Z Y - fderivWithin ℝ P.Γ P.S q.1 Z X Y -
      (P.Γ q.1 Z (P.Γ q.1 X Y) - P.Γ q.1 X (P.Γ q.1 Z Y))
    abel
  have hb := slot_bracket (P.Γ q.1 X) (P.Γ q.1 Z) (F q)
  rw [second,second,h,h,show P.D (P.D F) q X Z = _ from hF.second_symm hq X Z,Γ_symm hq Z X,hR,
    map_sub,map_sub,sub_apply,sub_apply,← hb]
  abel

omit [CompleteSpace V] in
/-- The array of first derivatives, with the derivative in the first slot. -/
def grad (P : LocalMetric V Θ) (F : V × Θ → V [×r]→L[ℝ] ℝ) (q : V × Θ) : V [×(r+1)]→L[ℝ] ℝ :=
  Chart.prependSlot (E := V) r (.id ℝ (V [×r]→L[ℝ] ℝ)) (P.covT F q)

omit [CompleteSpace V] in
theorem grad_apply (F : V × Θ → V [×r]→L[ℝ] ℝ) (q : V × Θ) (m : Fin (r+1) → V) :
    P.grad F q m = P.covT F q (m 0) (Fin.tail m) := rfl

theorem smooth_grad (hF : P.Smooth F) : P.Smooth (P.grad F) :=
  (smooth_covT hF).clm (Chart.prependSlot (E := V) r (.id ℝ (V [×r]→L[ℝ] ℝ)))

/-- The derivative of the array is the second derivative. -/
theorem covT_grad (hF : P.Smooth F) (hq : q ∈ P.R) (X a : V) (m : Fin r → V) :
    P.covT (P.grad F) q X (Fin.cons a m : Fin (r+1) → V) = P.second F q X a m := by
  have hd := smooth_covT (P := P) hF
  have h₁ : P.D (P.grad F) q X (Fin.cons a m : Fin (r+1) → V) =
      P.D (fun w => P.covT F w a) q X m := by
    rw [LocalMetric.D,LocalMetric.D,← Patch.D_eval_const (smooth_grad hF) hq,
      ← Patch.D_eval_const (hd.at a) hq]
    rfl
  have h₂ (i : Fin r) : P.grad F q (update (Fin.cons a m : Fin (r+1) → V) i.succ
      (P.Γ q.1 X (m i))) = P.covT F q a (update m i (P.Γ q.1 X (m i))) := by
    rw [← Fin.cons_update]
    rfl
  have h₃ : P.grad F q (update (Fin.cons a m : Fin (r+1) → V) 0 (P.Γ q.1 X a)) =
      P.covT F q (P.Γ q.1 X a) m := by
    rw [Fin.update_cons_zero]
    rfl
  rw [covT_apply,h₁,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,h₂,h₃]
  change _ = P.covT (fun w => P.covT F w a) q X m - P.covT F q (P.Γ q.1 X a) m
  rw [covT_apply (fun w => P.covT F w a)]
  ring

/-- The derivative along a variable field. -/
theorem covT_along (hF : P.Smooth F) {Z : V × Θ → V} (hZ : P.Smooth Z) (hq : q ∈ P.R) (X : V) :
    P.covT (fun w => P.covT F w (Z w)) q X =
      P.second F q X (Z q) + P.covT F q (P.cov Z q X) := by
  have hd := smooth_covT (P := P) hF
  change P.D (fun w => P.covT F w (Z w)) q X - slotAction (E := V) r (P.Γ q.1 X)
    (P.covT F q (Z q)) = P.D (fun w => P.covT F w (Z q)) q X - slotAction (E := V) r (P.Γ q.1 X)
      (P.covT F q (Z q)) - P.covT F q (P.Γ q.1 X (Z q)) + _
  rw [LocalMetric.D,LocalMetric.D,Patch.D_apply hd hZ hq,Patch.D_at hd hq,cov_apply,map_add]
  abel

end LocalMetric
end Curvature.Optical.AngularGeometry
