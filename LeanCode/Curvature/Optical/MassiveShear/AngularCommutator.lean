import Curvature.Optical.MassiveShear.SpatialCommutator

/-!
# The commutator of the angular and the section derivative, in a chart

For `st:a19-massive-shear:commutators`. The derivative of the projector acts on the derivative slot
and on each tensor slot. The extension of a screen tensor vanishes on the normal, and this identity
is differentiated once in space and once in the angle.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.LocalOptics

open Chart (Form Lin)
open Function (update)

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {P : LocalOptics V Θ} {q : V × Θ} {r : ℕ}
    {F : V × Θ → V [×r]→L[ℝ] ℝ} (ϑ : Θ)

/-- The angular derivative of the extension on a normal vector in one slot. -/
theorem dot_slot (hF : P.Screen F) (hq : q ∈ P.R) (m : Fin r → V) (i : Fin r) {H : V}
    (hH : P.proj q H = 0) : dot ϑ F q (update m i H) =
      -(P.g q.1 H (P.N q) * F q (update m i (P.W ϑ q))) := by
  have hz : P.dang ϑ F q (update m i H) = 0 := (hF.dang ϑ).zero hq m i hH
  rw [dot_split ϑ hF hq,hz,zero_sub,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Function.update_comm hj.symm,hF.zero hq _ i hH,mul_zero]
  · simp

/-- The derivatives of the full and of the projected angular derivative. -/
theorem covT_dang (hF : P.Screen F) (hq : q ∈ P.R) {a : V} (ha : P.proj q a = a) {m : Fin r → V}
    (hm : ∀ i, P.proj q (m i) = m i) : P.toLocalMetric.covT (dot ϑ F) q a m =
      P.toLocalMetric.covT (P.dang ϑ F) q a m -
        ∑ i, (P.jet q).theta a (m i) * F q (update m i (P.W ϑ q)) := by
  have hL := laws hq
  have hd : EqOn (P.dang ϑ F) (P.bar (dot ϑ F)) P.R := fun w hw => dang_eq ϑ hF hw
  rw [LocalMetric.covT_congr (P := P.toLocalMetric) hd hq,covT_bar (hF.smooth.dot ϑ) hq a hm,
    add_sub_assoc,← Finset.sum_sub_distrib,Finset.sum_eq_zero fun i _ => ?_,add_zero]
  have hn : P.g q.1 ((P.jet q).nor a (m i)) (P.N q) = -(P.jet q).theta a (m i) := by
    have h := hL.nor_screen a (m i)
    rw [show (P.jet q).proj a = a from ha] at h
    have ht : P.g q.1 (P.jet q).T (P.N q) = 0 := hL.TN
    have hNN : P.g q.1 (P.jet q).N (P.N q) = 1 := hL.NN
    rw [h,map_sub,map_smul,map_smul,sub_apply,smul_apply,smul_apply,ht,hNN]
    simp
  rw [dot_slot ϑ hF hq m i (hL.proj_nor a (m i)),hn]
  ring

/-- `[D_ω,d_P]F` on screen vectors, in every rank. -/
theorem angular_screen (hF : P.Screen F) (hq : q ∈ P.R) {a : V} (ha : P.proj q a = a)
    {m : Fin r → V} (hm : ∀ i, P.proj q (m i) = m i) :
    P.dang ϑ (P.nab F) q (Fin.cons a m : Fin (r+1) → V) -
        P.nab (P.dang ϑ F) q (Fin.cons a m : Fin (r+1) → V) =
      -(P.g q.1 a (P.W ϑ q) * P.DP F q (P.N q) m) +
        ∑ i, (P.g q.1 (m i) (P.W ϑ q) * F q (update m i ((P.jet q).sharp ((P.jet q).theta a))) -
          (P.jet q).theta a (m i) * F q (update m i (P.W ϑ q))) := by
  have hL := laws hq
  have hcov := LocalMetric.smooth_covT (P := P.toLocalMetric) hF.smooth
  have hM (i : Fin (r+1)) : P.proj q ((Fin.cons a m : Fin (r+1) → V) i) =
      (Fin.cons a m : Fin (r+1) → V) i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ha
    · exact hm j
  have hY (i : Fin r) : P.Smooth (fun w => P.proj w (m i)) := smooth_proj.at (m i)
  have hA : P.Smooth (fun w => P.proj w a) := smooth_proj.at a
  have hs {X : V} (hX : P.proj q X = X) :
      dot ϑ (fun w => P.proj w X) q = -P.g q.1 X (P.W ϑ q) • P.N q := by
    rw [Patch.dot_at ϑ smooth_proj hq]
    conv_lhs => rw [← hX]
    exact dot_proj_screen ϑ hq X
  have h₁ : P.dang ϑ (P.nab F) q (Fin.cons a m : Fin (r+1) → V) =
      dot ϑ (fun w => P.toLocalMetric.covT F w (P.proj w a) (fun i => P.proj w (m i))) q := by
    rw [dang_screen ϑ hF.nab hq hM]
    refine Patch.dot_congr ϑ (fun w hw => ?_) hq
    change P.DP F w (P.proj w a) m = _
    rw [DP_eq hF hw]
    rfl
  have h₂ := Patch.dot_eval ϑ (hcov.apply hA) hY hq
  have h₃ : dot ϑ (fun w => P.toLocalMetric.covT F w (P.proj w a)) q =
      -P.g q.1 a (P.W ϑ q) • P.toLocalMetric.covT F q (P.N q) +
        P.toLocalMetric.covT (dot ϑ F) q a := by
    rw [LocalMetric.dot_covT (P := P.toLocalMetric) ϑ hF.smooth hA hq,hs ha,map_smul,ha]
  have h₄ (i : Fin r) : P.toLocalMetric.covT F q a
      (update m i (dot ϑ (fun w => P.proj w (m i)) q)) =
        P.g q.1 (m i) (P.W ϑ q) * F q (update m i ((P.jet q).sharp ((P.jet q).theta a))) := by
    have hD : P.cov P.N q a =
        (P.jet q).sharp ((P.jet q).theta a) - (P.jet q).kappa a • (P.jet q).T := by
      have h := hL.DN_screen a
      rwa [show (P.jet q).proj a = a from ha,jet_DN hq] at h
    rw [hs (hm i),ContinuousMultilinearMap.map_update_smul,
      covT_slot hF hq smooth_N (fun _ hw => proj_N hw),hD,ContinuousMultilinearMap.map_update_sub,
      ContinuousMultilinearMap.map_update_smul,
      hF.zero hq m i (show P.proj q (P.jet q).T = 0 from proj_T hq),smul_zero,sub_zero,smul_eq_mul]
    ring
  have h₅ : P.nab (P.dang ϑ F) q (Fin.cons a m : Fin (r+1) → V) =
      P.toLocalMetric.covT (P.dang ϑ F) q a m := by
    rw [nab_apply,Fin.cons_zero,Fin.tail_cons,ha,DP_eq (hF.dang ϑ) hq,pull_eq _ hm]
  have h₆ : P.DP F q (P.N q) m = P.toLocalMetric.covT F q (P.N q) m := by
    rw [DP_eq hF hq,pull_eq _ hm]
  rw [funext hm] at h₂
  rw [h₁,h₂,h₃,h₅,h₆,ha,add_apply,smul_apply,covT_dang ϑ hF hq ha hm,Finset.sum_sub_distrib]
  simp only [h₄,smul_eq_mul]
  ring

end Curvature.Optical.AngularGeometry.LocalOptics
