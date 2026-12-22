import Curvature.Optical.AngularGeometry.Normal

/-!
# The angular–null commutator

`st:first-angular:commutator-lemma` in a chart, for screen tensors of every rank and for
screen vectors. Both orders of differentiation are written on the ambient extension.
The projections contribute the slot operation of `D_L N` along `W` and that of `W` along
`U`, which together are the algebraic action `J_{W,U}`.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Chart (Form Lin slotAction slotAction_apply)
open Function (update)

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℕ}

/-- The action `(J_{W,U}F)_{a₁…a_r} = ∑_i ∑_c (W_{a_i}U^c - U_{a_i}W^c) F_{a₁…c…a_r}`. The
covector of `W` is `w`, and `u` is the vector dual to `U`. -/
def action (w U : V →L[ℝ] ℝ) (u W : V) (F : V [×r]→L[ℝ] ℝ) : V [×r]→L[ℝ] ℝ :=
  slotAction (E := V) r (w.smulRight u - U.smulRight W) F

theorem action_apply (w U : V →L[ℝ] ℝ) (u W : V) (F : V [×r]→L[ℝ] ℝ) (m : Fin r → V) :
    action w U u W F m =
      ∑ i, (w (m i) * F (update m i u) - U (m i) * F (update m i W)) := by
  rw [action,slotAction_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change F (update m i (w (m i) • u - U (m i) • W)) = _
  rw [ContinuousMultilinearMap.map_update_sub,ContinuousMultilinearMap.map_update_smul,
    ContinuousMultilinearMap.map_update_smul]
  rfl

/-- In an orthonormal frame the action is the displayed double sum. -/
theorem action_frame {ι : Type*} [Fintype ι] {w U : V →L[ℝ] ℝ} {u W : V} {e : ι → V}
    (hu : u = ∑ c, U (e c) • e c) (hW : W = ∑ c, w (e c) • e c) (F : V [×r]→L[ℝ] ℝ)
    (m : Fin r → V) : action w U u W F m =
      ∑ i, ∑ c, (w (m i) * U (e c) - U (m i) * w (e c)) * F (update m i (e c)) := by
  rw [action_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (a : ι → ℝ) : F (update m i (∑ c, a c • e c)) = ∑ c, a c * F (update m i (e c)) := by
    rw [← ContinuousMultilinearMap.toContinuousLinearMap_apply,map_sum]
    simp only [map_smul,smul_eq_mul,ContinuousMultilinearMap.toContinuousLinearMap_apply]
  rw [hu,hW,h,h,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem action_zero (w U : V →L[ℝ] ℝ) (u W : V) (F : V [×0]→L[ℝ] ℝ) : action w U u W F = 0 :=
  ContinuousMultilinearMap.ext fun m => by rw [action_apply]; rfl
end

namespace LocalOptics

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {P : LocalOptics V Θ} {q : V × Θ} (ϑ : Θ) {r : ℕ}
    {F : V × Θ → V [×r]→L[ℝ] ℝ}

/-- The action `J_{W,U}` with the angular normal and the coefficient `U`. -/
def J (P : LocalOptics V Θ) (ϑ : Θ) (q : V × Θ) (F : V [×r]→L[ℝ] ℝ) : V [×r]→L[ℝ] ℝ :=
  action (P.g q.1 (P.W ϑ q)) (P.jet q).U (P.sharp q (P.jet q).U) (P.W ϑ q) F

omit [CompleteSpace V] in
/-- A field with vanishing projection only enters a differentiated screen tensor through
its own derivative. -/
theorem covT_slot (hF : P.Screen F) (hq : q ∈ P.R) {Z : V × Θ → V} (hZ : P.Smooth Z)
    (h0 : ∀ q ∈ P.R, P.proj q (Z q) = 0) (X : V) (m : Fin r → V) (i : Fin r) :
    P.toLocalMetric.covT F q X (update m i (Z q)) = -F q (update m i (P.cov Z q X)) := by
  let Y : Fin r → V × Θ → V := fun j q => update m i (Z q) j
  have hY (j : Fin r) : P.Smooth (Y j) := by
    by_cases hj : j = i
    · subst hj
      simpa [Y] using hZ
    · simpa [Y,hj] using Patch.Smooth.const (P := P.toPatch) (m j)
  have h := LocalMetric.eval_rule (P := P.toLocalMetric) hF.smooth hY hq X
  have he : P.toLocalMetric.D (fun q => F q (fun j => Y j q)) q = 0 := by
    rw [LocalMetric.D,
      Patch.D_congr (f' := fun _ => (0:ℝ)) (fun w hw => hF.zero hw m i (h0 w hw)) hq,
      Patch.D_const]
  rw [he,zero_apply,Finset.sum_eq_single i] at h
  · have hu : update (fun j => Y j q) i (P.cov (Y i) q X) = update m i (P.cov Z q X) := by
      have hi : Y i = Z := funext fun q => by simp [Y]
      rw [hi]
      exact Function.update_idem ..
    rw [hu] at h
    exact (neg_eq_of_add_eq_zero_left h.symm).symm
  · intro j _ hj
    have hc : update (fun j => Y j q) j (P.cov (Y j) q X) =
        update (update m j (P.cov (Y j) q X)) i (Z q) := Function.update_comm hj.symm ..
    rw [hc,hF.zero hq _ i (h0 q hq)]
  · simp

private theorem covT_dot (hF : P.Screen F) (hq : q ∈ P.R) (X : V) {m : Fin r → V}
    (hm : ∀ i, P.proj q (m i) = m i) : P.toLocalMetric.covT (dot ϑ F) q X m =
      P.toLocalMetric.covT (P.dang ϑ F) q X m -
        ∑ i, P.g q.1 (m i) (P.cov P.N q X) * F q (update m i (P.W ϑ q)) := by
  have hL := laws hq
  have hNm (i : Fin r) : P.g q.1 (m i) (P.N q) = 0 := by rw [← hm i]; exact hL.pair_N (m i)
  have hd := (hF.dang ϑ).smooth
  let G : V × Θ → V [×r]→L[ℝ] ℝ := fun q => P.dang ϑ F q - dot ϑ F q
  have hG : P.Smooth G := hd.sub (hF.smooth.dot ϑ)
  have hv (q : V × Θ) (hq : q ∈ P.R) (m : Fin r → V) :
      G q m = ∑ i, P.g q.1 (m i) (P.N q) * F q (update m i (P.W ϑ q)) := by
    change P.dang ϑ F q m - dot ϑ F q m = _
    rw [dot_split ϑ hF hq]
    ring
  have hs (i : Fin r) : P.Smooth (fun q => P.g q.1 (m i) (P.N q)) :=
    P.toLocalMetric.smooth_metric.apply₂ (.const (m i)) smooth_N
  have hw (i : Fin r) : P.Smooth (fun q => F q (update m i (P.W ϑ q))) := by
    refine hF.smooth.eval (Y := fun j q => update m i (P.W ϑ q) j) fun j => ?_
    by_cases hj : j = i
    · subst hj
      simpa using smooth_W (P := P) ϑ
    · simpa [hj] using Patch.Smooth.const (P := P.toPatch) (m j)
  have hc : P.toLocalMetric.covT G q X m =
      ∑ i, P.g q.1 (m i) (P.cov P.N q X) * F q (update m i (P.W ϑ q)) := by
    rw [LocalMetric.covT_apply,LocalMetric.D,← Patch.D_eval_const hG hq,
      Patch.D_congr (fun w hw => hv w hw m) hq,
      Patch.D_sum (fun i _ => (hs i).mul (hw i)) hq,sum_apply,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Patch.D_mul (hs i) (hw i) hq,hNm i,zero_mul,add_zero,hv q hq,Finset.sum_eq_single i]
    · have h := LocalMetric.compatible (P := P.toLocalMetric) (.const (m i)) smooth_N hq X
      rw [LocalMetric.cov_const] at h
      change P.D (fun q => P.g q.1 (m i) (P.N q)) q X = _ at h
      change P.D (fun q => P.g q.1 (m i) (P.N q)) q X * _ - _ = _
      rw [h,Function.update_self,Function.update_idem]
      ring
    · intro j _ hj
      rw [Function.update_of_ne hj,hNm j,zero_mul]
    · simp
  have hsub : P.toLocalMetric.covT G q X m =
      P.toLocalMetric.covT (P.dang ϑ F) q X m - P.toLocalMetric.covT (dot ϑ F) q X m := by
    simp only [LocalMetric.covT_apply]
    rw [show P.toLocalMetric.D G q =
        P.toLocalMetric.D (P.dang ϑ F) q - P.toLocalMetric.D (dot ϑ F) q
      from Patch.D_sub hd (hF.smooth.dot ϑ) hq]
    change _ - ∑ i, (P.dang ϑ F q _ - dot ϑ F q _) = _
    rw [Finset.sum_sub_distrib]
    change (P.toLocalMetric.D (P.dang ϑ F) q X m - P.toLocalMetric.D (dot ϑ F) q X m) - _ = _
    ring
  rw [← hc,hsub]
  ring

/-- The commutator formula for screen tensors, in every rank and at every point. -/
theorem commutator (hF : P.Screen F) (hq : q ∈ P.R) :
    P.dang ϑ (fun q => P.DP F q (P.L q)) q - P.DP (P.dang ϑ F) q (P.L q) =
      P.DP F q (P.W ϑ q) + P.J ϑ q (F q) := by
  have hL := laws hq
  have hF' := hF.dang ϑ
  have hD := hF.DP smooth_L
  have hJ (m : Fin r → V) : P.J ϑ q (F q) (fun i => P.proj q (m i)) = P.J ϑ q (F q) m := by
    rw [J,action_apply,action_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hu (Z : V) : F q (update (fun i => P.proj q (m i)) i Z) = F q (update m i Z) := by
      refine hF.congr hq fun j => ?_
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj,proj_proj hq]
    rw [hu,hu,show (P.jet q).U (P.proj q (m i)) = _ from hL.U_proj (m i),
      show P.g q.1 (P.W ϑ q) (P.proj q (m i)) = P.g q.1 (P.proj q (P.W ϑ q)) (m i) from
        (hL.proj_symm _ _).symm,proj_W ϑ hq]
  ext m'
  change P.dang ϑ (fun q => P.DP F q (P.L q)) q m' - P.DP (P.dang ϑ F) q (P.L q) m' =
    P.DP F q (P.W ϑ q) m' + P.J ϑ q (F q) m'
  rw [← hJ m',dang_eq ϑ hD hq,pull_apply,DP_eq hF' hq,pull_apply,DP_eq hF hq,pull_apply]
  set m : Fin r → V := fun i => P.proj q (m' i) with hmdef
  have hm (i : Fin r) : P.proj q (m i) = m i := proj_proj hq (m' i)
  have hcov := LocalMetric.smooth_covT (P := P.toLocalMetric) hF.smooth
  have hY (i : Fin r) : P.Smooth (fun q => P.proj q (m i)) := smooth_proj.at (m i)
  have h₁ : dot ϑ (fun q => P.DP F q (P.L q)) q m =
      dot ϑ (fun q => P.toLocalMetric.covT F q (P.L q) (fun i => P.proj q (m i))) q := by
    rw [← Patch.dot_eval_const ϑ hD.smooth hq]
    exact Patch.dot_congr ϑ (fun w hw => by rw [DP_eq hF hw]; rfl) hq
  have h₂ := Patch.dot_eval ϑ (hcov.apply smooth_L) hY hq
  have h₃ : dot ϑ (fun q => P.toLocalMetric.covT F q (P.L q)) q =
      P.toLocalMetric.covT F q (P.W ϑ q) + P.toLocalMetric.covT (dot ϑ F) q (P.L q) := by
    rw [← dot_L ϑ hq]
    exact LocalMetric.dot_covT (P := P.toLocalMetric) ϑ hF.smooth smooth_L hq
  have h₄ (i : Fin r) : P.toLocalMetric.covT F q (P.L q)
      (update m i (dot ϑ (fun q => P.proj q (m i)) q)) =
        P.g q.1 (P.W ϑ q) (m i) * F q (update m i (P.sharp q (P.jet q).U)) := by
    have hp : dot ϑ (fun q => P.proj q (m i)) q = -P.g q.1 (m i) (P.W ϑ q) • P.N q := by
      rw [Patch.dot_at ϑ smooth_proj hq]
      conv_lhs => rw [← hm i]
      exact dot_proj_screen ϑ hq (m i)
    rw [hp,ContinuousMultilinearMap.map_update_smul,
      covT_slot hF hq smooth_N (fun _ hw => proj_N hw),row_normal hq,
      ContinuousMultilinearMap.map_update_sub,ContinuousMultilinearMap.map_update_smul,
      hF.zero hq m i (proj_T hq),smul_zero,sub_zero,P.symm _ hq.1 (m i),smul_eq_mul]
    ring
  have h₅ (i : Fin r) : P.g q.1 (m i) (P.cov P.N q (P.L q)) = (P.jet q).U (m i) := by
    have hT : P.g q.1 (m i) (P.T q.1) = 0 := by rw [← hm i]; exact hL.pair_T (m i)
    rw [row_normal hq,map_sub,map_smul,hT,smul_zero,sub_zero,P.symm _ hq.1]
    exact hL.sharp_pair _ _
  rw [funext hm] at h₂
  rw [h₁,h₂,h₃,add_apply,covT_dot ϑ hF hq (P.L q) hm,J,action_apply]
  simp only [h₄,h₅]
  rw [Finset.sum_sub_distrib]
  ring

/-- The commutator on screen vector fields. -/
theorem commutator_vector {Y : V × Θ → V} (hY : P.Smooth Y) (hs : ∀ q ∈ P.R, P.proj q (Y q) = Y q)
    (hq : q ∈ P.R) :
    P.dangV ϑ (fun q => P.DV Y q (P.L q)) q - P.DV (P.dangV ϑ Y) q (P.L q) =
      P.DV Y q (P.W ϑ q) + (P.jet q).U (Y q) • P.W ϑ q -
        P.g q.1 (P.W ϑ q) (Y q) • P.sharp q (P.jet q).U := by
  have hL := laws hq
  have hc := P.toLocalMetric.smooth_cov hY
  have hYN (w : V × Θ) (hw : w ∈ P.R) : P.g w.1 (Y w) (P.N w) = 0 := by
    rw [← hs w hw]; exact (laws hw).pair_N (Y w)
  have hUs : P.proj q (P.sharp q (P.jet q).U) = P.sharp q (P.jet q).U := hL.sharp_proj hL.U_proj
  -- the derivative of the projection
  have h₁ : dot ϑ (fun q => P.DV Y q (P.L q)) q = _ :=
    Patch.dot_apply ϑ smooth_proj (hc.apply smooth_L) hq
  have h₂ : dot ϑ (fun q => P.cov Y q (P.L q)) q = _ :=
    LocalMetric.dot_cov (P := P.toLocalMetric) ϑ hY smooth_L hq
  have hg : P.g q.1 (P.cov Y q (P.L q)) (P.N q) = -(P.jet q).U (Y q) := by
    have h := LocalMetric.compatible (P := P.toLocalMetric) hY smooth_N hq (P.L q)
    have h0 : P.toLocalMetric.D (fun q => P.g q.1 (Y q) (P.N q)) q = 0 := by
      rw [LocalMetric.D,Patch.D_congr (f' := fun _ => (0:ℝ)) hYN hq,Patch.D_const]
    have hT : P.g q.1 (Y q) (P.T q.1) = 0 := by rw [← hs q hq]; exact hL.pair_T (Y q)
    rw [h0,zero_apply,show P.toLocalMetric.cov P.N q (P.L q) = _ from row_normal hq,map_sub,
      map_smul,
      hT,smul_zero,sub_zero,P.symm _ hq.1 (Y q),
      show P.g q.1 (P.sharp q (P.jet q).U) (Y q) = _ from hL.sharp_pair _ _] at h
    change P.g q.1 (P.toLocalMetric.cov Y q (P.L q)) (P.N q) = _
    linarith
  -- the angular derivative and its projection
  have h₃ (w : V × Θ) (hw : w ∈ P.R) :
      dot ϑ Y w = P.dangV ϑ Y w - P.g w.1 (P.W ϑ w) (Y w) • P.N w := by
    have ht : P.g w.1 (dot ϑ Y w) (P.T w.1) = 0 := by
      have h := LocalMetric.dot_pair (P := P.toLocalMetric) ϑ hY smooth_Tq hw
      rw [Patch.dot_congr ϑ (f' := fun _ => (0:ℝ)) (fun w hw => by
        rw [← hs w hw]; exact (laws hw).pair_T (Y w)) hw,Patch.dot_const,dot_T,map_zero,
        add_zero] at h
      exact h.symm
    have hn : P.g w.1 (dot ϑ Y w) (P.N w) = -P.g w.1 (P.W ϑ w) (Y w) := by
      have h := LocalMetric.dot_pair (P := P.toLocalMetric) ϑ hY smooth_N hw
      rw [Patch.dot_congr ϑ (f' := fun _ => (0:ℝ)) hYN hw,Patch.dot_const,
        P.symm _ hw.1 (Y w)] at h
      change 0 = P.g w.1 (dot ϑ Y w) (P.N w) + P.g w.1 (P.W ϑ w) (Y w) at h
      linarith
    rw [dangV,proj_apply,ht,hn]
    module
  have hdY : P.Smooth (P.dangV ϑ Y) := smooth_proj.apply (hY.dot ϑ)
  have ha : P.Smooth (fun q => P.g q.1 (P.W ϑ q) (Y q)) :=
    P.toLocalMetric.smooth_metric.apply₂ (smooth_W ϑ) hY
  have h₄ : P.cov (dot ϑ Y) q (P.L q) = P.cov (P.dangV ϑ Y) q (P.L q) -
      (P.D (fun q => P.g q.1 (P.W ϑ q) (Y q)) q (P.L q) • P.N q +
        P.g q.1 (P.W ϑ q) (Y q) • P.cov P.N q (P.L q)) := by
    rw [show P.cov (dot ϑ Y) q = _ from LocalMetric.cov_congr (P := P.toLocalMetric) h₃ hq,
      show P.toLocalMetric.cov (fun w => P.dangV ϑ Y w - P.g w.1 (P.W ϑ w) (Y w) • P.N w) q = _ from
        LocalMetric.cov_sub (P := P.toLocalMetric) hdY (ha.smul smooth_N) hq]
    rw [sub_apply]
    congr 1
    exact LocalMetric.cov_smul (P := P.toLocalMetric) ha smooth_N hq (P.L q)
  rw [dangV,h₁,h₂,dot_proj ϑ hq,hg,dot_L ϑ hq]
  change _ - P.proj q (P.cov (P.dangV ϑ Y) q (P.L q)) = P.proj q (P.cov Y q (P.W ϑ q)) + _ - _
  change P.proj q (_ + P.proj q (P.cov Y q (P.W ϑ q) + P.cov (dot ϑ Y) q (P.L q))) - _ = _
  rw [h₄,row_normal hq]
  simp only [map_add,map_sub,map_smul,proj_proj hq,proj_N hq,proj_T hq,proj_W ϑ hq,hUs,smul_zero,
    sub_zero,zero_sub,zero_add]
  module

end LocalOptics
end Curvature.Optical.AngularGeometry
