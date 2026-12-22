import Curvature.Optical.AngularGeometry.Local
import Curvature.Optical.AngularGeometry.Forms

/-!
# Covariant tensors at every rank

The tensor derivative rule in `st:fm114-1:geometry` for forms with any number of
slots. The covariant derivative is the coordinate derivative minus one Christoffel
term per slot. Both evaluation rules follow by differentiating a multilinear form
in all its arguments. The empty tensor is included.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Chart (Form Lin slotAction slotAction_apply)
open Function (update)

section
variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {r : ℕ}

namespace Patch

variable {P : Patch V Θ} {q : V × Θ} (ϑ : Θ) {F : V × Θ → V [×r]→L[ℝ] ℝ}
    {Y : Fin r → V × Θ → V}

theorem Smooth.pull {A : V × Θ → V →L[ℝ] V} (hA : P.Smooth A) (hF : P.Smooth F) :
    P.Smooth (fun q => pull (A q) (F q)) := by
  let C := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    ℝ (fun _ : Fin r => V) (fun _ : Fin r => V) ℝ
  have hC := ContinuousMultilinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := fun _ : Fin r => V →L[ℝ] V)
    (F := (V [×r]→L[ℝ] ℝ) →L[ℝ] V [×r]→L[ℝ] ℝ) C
  have h : ContDiff ℝ ∞ (fun B : V →L[ℝ] V => C (fun _ => B)) :=
    hC.comp (contDiff_pi.mpr fun _ => contDiff_id)
  exact (Smooth.map h hA).apply hF

theorem Smooth.eval (hF : P.Smooth F) (hY : ∀ i, P.Smooth (Y i)) :
    P.Smooth (fun q => F q (fun i => Y i q)) := by
  let C := (ContinuousLinearMap.id ℝ (V [×r]→L[ℝ] ℝ)).continuousMultilinearMapOption
  have h : ContDiff ℝ ∞ (fun w : (V [×r]→L[ℝ] ℝ) × (Fin r → V) => C fun _ => w) :=
    C.contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id)
  exact h.comp_contDiffOn (hF.prodMk (contDiffOn_pi.mpr hY))

theorem D_eval (hF : P.Smooth F) (hY : ∀ i, P.Smooth (Y i)) (hq : q ∈ P.R) (X : V) :
    P.D (fun q => F q (fun i => Y i q)) q X = P.D F q X (fun i => Y i q) +
      ∑ i, F q (update (fun i => Y i q) i (P.D (Y i) q X)) := by
  rw [D_eq_of hq ((hF.hasD hq).continuousMultilinearMap_apply fun i => (hY i).hasD hq)]
  simp

theorem D_eval_const (hF : P.Smooth F) (hq : q ∈ P.R) (X : V) (m : Fin r → V) :
    P.D (fun q => F q m) q X = P.D F q X m := by
  rw [D_eval (Y := fun i _ => m i) hF (fun i => .const (m i)) hq]
  simp only [D_const,zero_apply,update_zero,Finset.sum_const_zero,
    add_zero]

theorem dot_eval (hF : P.Smooth F) (hY : ∀ i, P.Smooth (Y i)) (hq : q ∈ P.R) :
    dot ϑ (fun q => F q (fun i => Y i q)) q = dot ϑ F q (fun i => Y i q) +
      ∑ i, F q (update (fun i => Y i q) i (dot ϑ (Y i) q)) := by
  have h := (hF.hasDot ϑ hq).hasFDerivAt.continuousMultilinearMap_apply
    (g := fun i r => Y i (q.1,q.2+r•ϑ)) fun i => ((hY i).hasDot ϑ hq).hasFDerivAt
  rw [dot_eq_of ϑ (hF.eval hY) hq h.hasDerivAt]
  simp

theorem dot_eval_const (hF : P.Smooth F) (hq : q ∈ P.R) (m : Fin r → V) :
    dot ϑ (fun q => F q m) q = dot ϑ F q m := by
  rw [dot_eval (Y := fun i _ => m i) ϑ hF (fun i => .const (m i)) hq]
  simp only [dot_const,update_zero,Finset.sum_const_zero,add_zero]

end Patch

namespace LocalMetric

variable {P : LocalMetric V Θ} {q : V × Θ} (ϑ : Θ) {F : V × Θ → V [×r]→L[ℝ] ℝ}
    {Y : Fin r → V × Θ → V}

/-- The covariant derivative of a tensor, as a linear map of the direction. -/
def covT (P : LocalMetric V Θ) (F : V × Θ → V [×r]→L[ℝ] ℝ) (q : V × Θ) :
    V →L[ℝ] V [×r]→L[ℝ] ℝ :=
  P.D F q - ((slotAction (E := V) r).flip (F q)).comp (P.Γ q.1)

theorem covT_apply (F : V × Θ → V [×r]→L[ℝ] ℝ) (q : V × Θ) (X : V) (m : Fin r → V) :
    P.covT F q X m = P.D F q X m - ∑ i, F q (update m i (P.Γ q.1 X (m i))) := by
  change P.D F q X m - slotAction (E := V) r (P.Γ q.1 X) (F q) m = _
  rw [slotAction_apply]

private theorem smooth_action (hF : P.Smooth F) :
    P.Smooth (fun q => (slotAction (E := V) r).flip (F q)) :=
  Patch.Smooth.map (L := (slotAction (E := V) r).flip) (ContinuousLinearMap.contDiff _) hF

theorem smooth_covT [CompleteSpace V] (hF : P.Smooth F) : P.Smooth (P.covT F) :=
  hF.D.sub ((smooth_action hF).comp (.lift P.smooth_Γ))

theorem covT_congr {F' : V × Θ → V [×r]→L[ℝ] ℝ} (h : EqOn F F' P.R) (hq : q ∈ P.R) :
    P.covT F q = P.covT F' q := by rw [covT,covT,D,D,Patch.D_congr h hq,h hq]

/-- The tensor evaluation rule `X(F(Y)) = (D_X F)(Y) + ∑ F(…,D_X Y_i,…)`. -/
theorem eval_rule (hF : P.Smooth F) (hY : ∀ i, P.Smooth (Y i)) (hq : q ∈ P.R) (X : V) :
    P.D (fun q => F q (fun i => Y i q)) q X = P.covT F q X (fun i => Y i q) +
      ∑ i, F q (update (fun i => Y i q) i (P.cov (Y i) q X)) := by
  rw [Patch.D_eval hF hY hq,covT_apply]
  simp only [cov_apply,ContinuousMultilinearMap.map_update_add,Finset.sum_add_distrib]
  ring

/-- The angular derivative differentiates the direction and the tensor. -/
theorem dot_covT [CompleteSpace V] (hF : P.Smooth F) {X : V × Θ → V} (hX : P.Smooth X)
    (hq : q ∈ P.R) :
    dot ϑ (fun q => P.covT F q (X q)) q =
      P.covT F q (dot ϑ X q) + P.covT (dot ϑ F) q (X q) := by
  have hG : P.Smooth (fun q => P.Γ q.1) := .lift P.smooth_Γ
  have h : dot ϑ (P.covT F) q = P.covT (dot ϑ F) q := by
    ext Z m
    have hf := smooth_covT (P := P) hF
    rw [← Patch.dot_at ϑ hf hq,← Patch.dot_eval_const ϑ (hf.at Z) hq]
    have he : (fun q => P.covT F q Z m) =
        fun q => P.D F q Z m - ∑ i, F q (update m i (P.Γ q.1 Z (m i))) :=
      funext fun q => covT_apply F q Z m
    have hd (i : Fin r) : P.Smooth (fun q => F q (update m i (P.Γ q.1 Z (m i)))) := by
      have hh := hF.eval (Y := fun j q => update m i (P.Γ q.1 Z (m i)) j) fun j => by
        by_cases hj : j = i
        · subst hj
          simpa using (hG.at Z).at (m j)
        · simpa [hj] using Patch.Smooth.const (P := P.toPatch) (m j)
      exact hh
    have hk (i : Fin r) : dot ϑ (fun q => F q (update m i (P.Γ q.1 Z (m i)))) q =
        dot ϑ F q (update m i (P.Γ q.1 Z (m i))) := by
      have hh := Patch.dot_eval ϑ hF (Y := fun j q => update m i (P.Γ q.1 Z (m i)) j)
        (fun j => by
          by_cases hj : j = i
          · subst hj
            simpa using (hG.at Z).at (m j)
          · simpa [hj] using Patch.Smooth.const (P := P.toPatch) (m j)) hq
      have hz (j : Fin r) : dot ϑ (fun q => update m i (P.Γ q.1 Z (m i)) j) q = 0 :=
        Patch.dot_lift ϑ (fun z => update m i (P.Γ z Z (m i)) j) q
      simp only [hz,update_zero,Finset.sum_const_zero,add_zero] at hh
      exact hh
    have hz : P.Smooth (fun q => P.D F q Z m) :=
      ((hF.D.at Z).eval (Y := fun i _ => m i) fun i => .const (m i))
    rw [he,Patch.dot_sub ϑ hz (.sum fun i _ => hd i) hq,Patch.dot_sum ϑ (fun i _ => hd i) hq,
      covT_apply]
    simp only [hk]
    rw [Patch.dot_eval_const ϑ (hF.D.at Z) hq,Patch.dot_at ϑ hF.D hq,hF.dot_D ϑ hq]
  have hh : dot ϑ (fun q => P.covT F q (X q)) q = dot ϑ (P.covT F) q (X q) +
      P.covT F q (dot ϑ X q) := Patch.dot_apply ϑ (smooth_covT hF) hX hq
  rw [h,add_comm] at hh
  exact hh

end LocalMetric
end
end Curvature.Optical.AngularGeometry
