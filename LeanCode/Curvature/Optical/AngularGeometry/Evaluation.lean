import Curvature.Optical.AngularGeometry.Screen

/-!
# Evaluation rules for projected derivatives

The two displayed rules of `st:fm114-1:geometry` in a chart. The derivative `D^P F` is given by
the tensor rule on screen fields. The derivative of another smooth extension of `F` differs on
the screen only through the normal components of the derivatives of the arguments.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Function (update)

namespace Patch

variable {V Θ G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [NormedAddCommGroup G] [NormedSpace ℝ G] {P : Patch V Θ} {q : V × Θ}
    {f : V × Θ → ℝ}

/-- A gradient formed with an angle independent fibre map commutes with the angular
derivative. -/
theorem dot_gradient (ϑ : Θ) (C : V → (V →L[ℝ] ℝ) →L[ℝ] G) (hf : P.Smooth f) (hq : q ∈ P.R) :
    dot ϑ (fun q => C q.1 (P.D f q)) q = C q.1 (P.D (dot ϑ f) q) := by
  rw [dot_fiber ϑ C hf.D hq,hf.dot_D ϑ hq]

end Patch

namespace LocalOptics

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {P : LocalOptics V Θ} {q : V × Θ} {r : ℕ}
    {F F' : V × Θ → V [×r]→L[ℝ] ℝ} {Y : Fin r → V × Θ → V}

/-- `(D^P_X F)(Y) = X(F(Y)) - ∑ F(…,D^P_X Y_i,…)` on screen fields. -/
theorem DP_eval (hF : P.Screen F) (hY : ∀ i, P.Smooth (Y i))
    (hs : ∀ i, ∀ q ∈ P.R, P.proj q (Y i q) = Y i q) (hq : q ∈ P.R) (X : V) :
    P.DP F q X (fun i => Y i q) = P.D (fun q => F q (fun i => Y i q)) q X -
      ∑ i, F q (update (fun i => Y i q) i (P.DV (Y i) q X)) := by
  have h := LocalMetric.eval_rule (P := P.toLocalMetric) hF.smooth hY hq X
  rw [DP_eq hF hq,pull_eq _ fun i => hs i q hq]
  simp only [DV,hF.update_proj hq]
  exact eq_sub_of_add_eq h.symm

/-- Two smooth extensions of a screen tensor have derivatives which differ on screen fields by
the values of their difference on the components of `D_X Y_i` normal to the screen. -/
theorem extension (hF : P.Screen F) (hF' : P.Smooth F') (he : ∀ q ∈ P.R, P.bar F' q = F q)
    (hY : ∀ i, P.Smooth (Y i)) (hs : ∀ i, ∀ q ∈ P.R, P.proj q (Y i q) = Y i q) (hq : q ∈ P.R)
    (X : V) : (P.toLocalMetric.covT F' q X - P.toLocalMetric.covT F q X) (fun i => Y i q) =
      -∑ i, (F' q - F q) (update (fun i => Y i q) i (P.cov (Y i) q X - P.DV (Y i) q X)) := by
  have h := LocalMetric.eval_rule (P := P.toLocalMetric) hF.smooth hY hq X
  have h' := LocalMetric.eval_rule (P := P.toLocalMetric) hF' hY hq X
  have hv (w : V × Θ) (hw : w ∈ P.R) : F' w (fun i => Y i w) = F w (fun i => Y i w) := by
    rw [← he w hw,bar_apply]
    exact congrArg (F' w) (funext fun i => (hs i w hw).symm)
  have hd : P.toLocalMetric.D (fun q => F' q (fun i => Y i q)) q =
      P.toLocalMetric.D (fun q => F q (fun i => Y i q)) q := Patch.D_congr hv hq
  have hz (i : Fin r) : (F' q - F q) (update (fun i => Y i q) i (P.DV (Y i) q X)) = 0 := by
    rw [sub_apply,sub_eq_zero,← he q hq,bar_apply]
    refine congrArg (F' q) (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj; simp [DV,proj_proj hq]
    · simp [hj,hs j q hq]
  simp only [ContinuousMultilinearMap.map_update_sub,hz,sub_zero]
  rw [hd,h] at h'
  simp only [sub_apply,Finset.sum_sub_distrib]
  change _ + ∑ i, F q (update (fun i => Y i q) i (P.cov (Y i) q X)) =
    _ + ∑ i, F' q (update (fun i => Y i q) i (P.cov (Y i) q X)) at h'
  linarith

end LocalOptics
end Curvature.Optical.AngularGeometry
