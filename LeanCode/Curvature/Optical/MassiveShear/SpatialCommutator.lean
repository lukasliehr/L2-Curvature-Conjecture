import Curvature.Optical.MassiveShear.NormalMaps
import Curvature.Optical.MassiveShear.TensorRicci

/-!
# The commutator of a projected derivative with the section derivative, in a chart

For `st:a19-massive-shear:commutators`. The derivative of the projection acts in every slot by the
normal map `C`, and a normal vector in a slot of a differentiated screen tensor is moved to its
adjoint. With the Ricci identity this gives `[D_Z,d_P]` for every smooth field `Z` and every rank.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.LocalOptics

open Chart (Form Lin slotAction slotAction_apply)
open Function (update)

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {P : LocalOptics V Θ} {q : V × Θ} {r : ℕ}
    {F : V × Θ → V [×r]→L[ℝ] ℝ}

/-- The section derivative `d_P F`, with the derivative in the first slot. -/
def nab (P : LocalOptics V Θ) (F : V × Θ → V [×r]→L[ℝ] ℝ) : V × Θ → V [×(r+1)]→L[ℝ] ℝ :=
  P.bar (P.toLocalMetric.grad (P.bar F))

theorem nab_apply (F : V × Θ → V [×r]→L[ℝ] ℝ) (q : V × Θ) (m : Fin (r+1) → V) :
    P.nab F q m = P.DP F q (P.proj q (m 0)) (Fin.tail m) := rfl

variable [CompleteSpace V]

theorem Screen.nab (hF : P.Screen F) : P.Screen (P.nab F) :=
  .of_smooth (LocalMetric.smooth_grad (P := P.toLocalMetric)
    (Patch.Smooth.pull smooth_proj hF.smooth))

theorem jet_DN (hq : q ∈ P.R) (X : V) : (P.jet q).DN X = P.cov P.N q X :=
  (congrArg (fun A : V →L[ℝ] V => A X)
    (LocalMetric.cov_sub (P := P.toLocalMetric) smooth_L smooth_Tq hq)).symm

/-- The normal part of the derivative of a screen vector field. -/
theorem cov_normal {Y : V × Θ → V} (hY : P.Smooth Y) (hs : ∀ q ∈ P.R, P.proj q (Y q) = Y q)
    (hq : q ∈ P.R) (X : V) : P.cov Y q X = P.DV Y q X + (P.jet q).nor X (Y q) := by
  have hL := laws hq
  have key {H : V × Θ → V} (hH : P.Smooth H) (h0 : ∀ q ∈ P.R, P.g q.1 (Y q) (H q) = 0) :
      P.g q.1 (P.cov Y q X) (H q) = -P.g q.1 (P.cov H q X) (Y q) := by
    have h := LocalMetric.compatible (P := P.toLocalMetric) hY hH hq X
    have hz : P.toLocalMetric.D (fun q => P.g q.1 (Y q) (H q)) q = 0 := by
      rw [LocalMetric.D,Patch.D_congr (f' := fun _ => (0:ℝ)) h0 hq,Patch.D_const]
    rw [hz,zero_apply,P.symm _ hq.1 (Y q)] at h
    exact (neg_eq_of_add_eq_zero_left h.symm).symm
  have hT := key smooth_Tq fun w hw => by rw [← hs w hw]; exact (laws hw).pair_T _
  have hN := key smooth_N fun w hw => by rw [← hs w hw]; exact (laws hw).pair_N _
  rw [← jet_DN hq] at hN
  have h := Jet.Laws.split (j := P.jet q) (P.cov Y q X)
  rw [Jet.nor_apply,show (P.jet q).proj (Y q) = Y q from hs q hq]
  refine h.trans ?_
  change P.proj q (P.cov Y q X) - P.g q.1 (P.cov Y q X) (P.Tq q) • (P.jet q).T +
    P.g q.1 (P.cov Y q X) (P.N q) • (P.jet q).N = _
  rw [hT,hN]
  change _ = P.proj q (P.cov Y q X) + (P.g q.1 (P.cov P.Tq q X) (Y q) • (P.jet q).T -
    P.g q.1 ((P.jet q).DN X) (Y q) • (P.jet q).N)
  module

/-- The derivative of a projected extension. The derivative of the projection is the normal map in
every slot. -/
theorem covT_bar (hF : P.Smooth F) (hq : q ∈ P.R) (X : V) {m : Fin r → V}
    (hm : ∀ i, P.proj q (m i) = m i) : P.toLocalMetric.covT (P.bar F) q X m =
      P.toLocalMetric.covT F q X m + ∑ i, F q (update m i ((P.jet q).nor X (m i))) := by
  let Y : Fin r → V × Θ → V := fun i w => P.proj w (m i)
  have hY (i : Fin r) : P.Smooth (Y i) := smooth_proj.at (m i)
  have hs (i : Fin r) (w : V × Θ) (hw : w ∈ P.R) : P.proj w (Y i w) = Y i w := proj_proj hw _
  have hv : (fun i => Y i q) = m := funext hm
  have h₁ := LocalMetric.eval_rule (P := P.toLocalMetric) hF hY hq X
  have h₂ := LocalMetric.eval_rule (P := P.toLocalMetric) (Screen.of_smooth hF).smooth hY hq X
  have he : P.toLocalMetric.D (fun w => P.bar F w (fun i => Y i w)) q =
      P.toLocalMetric.D (fun w => F w (fun i => Y i w)) q :=
    Patch.D_congr (fun w hw => by
      change F w (fun i => P.proj w (Y i w)) = _
      rw [funext fun i => hs i w hw]) hq
  rw [he,h₁,hv] at h₂
  rw [eq_sub_of_add_eq h₂.symm,add_sub_assoc,← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  have hb : P.bar F q (update m i (P.cov (Y i) q X)) = F q (update m i (P.DV (Y i) q X)) := by
    change F q (fun j => P.proj q (update m i (P.cov (Y i) q X) j)) = _
    refine congrArg _ (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      rfl
    · simp only [Function.update_of_ne hj,hm]
  rw [hb,cov_normal (hY i) (hs i) hq X,ContinuousMultilinearMap.map_update_add,add_sub_cancel_left,
    show Y i q = m i from hm i]

/-- A normal vector in a slot of a differentiated screen tensor. -/
theorem covT_normal (hF : P.Screen F) (hq : q ∈ P.R) (X : V) (m : Fin r → V) (i : Fin r) {H : V}
    (hH : P.proj q H = 0) : P.toLocalMetric.covT F q X (update m i H) =
      F q (update m i ((P.jet q).adj X H)) := by
  have hL := laws hq
  obtain ⟨a,c,hac⟩ : ∃ a c : ℝ, H = a • (P.jet q).T + c • (P.jet q).N :=
    ⟨_,_,Jet.Laws.normal_split hH⟩
  have hZ : P.Smooth (fun w => a • P.Tq w + c • P.N w) :=
    ((Patch.Smooth.const a).smul smooth_Tq).add ((Patch.Smooth.const c).smul smooth_N)
  have h := covT_slot hF hq hZ (fun w hw => by
    rw [map_add,map_smul,map_smul,proj_N hw,show P.proj w (P.Tq w) = 0 from proj_T hw,smul_zero,
      smul_zero,add_zero]) X m i
  have hc : P.cov (fun w => a • P.Tq w + c • P.N w) q X =
      a • (P.jet q).DT X + c • (P.jet q).DN X := by
    have h₁ := LocalMetric.cov_add (P := P.toLocalMetric)
      ((Patch.Smooth.const a).smul smooth_Tq) ((Patch.Smooth.const c).smul smooth_N) hq
    have h₂ := LocalMetric.cov_smul (P := P.toLocalMetric) (.const a) smooth_Tq hq X
    have h₃ := LocalMetric.cov_smul (P := P.toLocalMetric) (.const c) smooth_N hq X
    rw [LocalMetric.D,Patch.D_const,zero_apply,zero_smul,zero_add] at h₂ h₃
    rw [jet_DN hq]
    exact (congrArg (fun A : V →L[ℝ] V => A X) h₁).trans (congrArg₂ (· + ·) h₂ h₃)
  have he : H = a • P.Tq q + c • P.N q := hac
  rw [← he,hc] at h
  rw [h,hac,hL.adj_combination,← hF.update_proj hq,← neg_one_smul ℝ
    ((P.jet q).proj (a • (P.jet q).DT X + c • (P.jet q).DN X)),
    ContinuousMultilinearMap.map_update_smul,neg_one_smul]
  rfl

/-- `[D_Z,d_P]F` on screen vectors, for every smooth field `Z`. -/
theorem commutator_screen (hF : P.Screen F) (hq : q ∈ P.R) {Z : V × Θ → V} (hZ : P.Smooth Z)
    {a : V} (ha : P.proj q a = a) {m : Fin r → V} (hm : ∀ i, P.proj q (m i) = m i) :
    P.DP (P.nab F) q (Z q) (Fin.cons a m : Fin (r+1) → V) -
        P.nab (fun w => P.DP F w (Z w)) q (Fin.cons a m : Fin (r+1) → V) =
      -P.toLocalMetric.covT F q (P.cov Z q a - (P.jet q).nor (Z q) a) m -
        ∑ i, F q (update m i (P.Rop q.1 (Z q) a (m i) +
          ((P.jet q).adj (Z q) ((P.jet q).nor a (m i)) -
            (P.jet q).adj a ((P.jet q).nor (Z q) (m i))))) := by
  have hL := laws hq
  let G := P.toLocalMetric.grad F
  have hG : P.Smooth G := LocalMetric.smooth_grad (P := P.toLocalMetric) hF.smooth
  have hcov := LocalMetric.smooth_covT (P := P.toLocalMetric) hF.smooth
  have hM (i : Fin (r+1)) : P.proj q ((Fin.cons a m : Fin (r+1) → V) i) =
      (Fin.cons a m : Fin (r+1) → V) i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ha
    · exact hm j
  have hN : EqOn (P.nab F) (P.bar G) P.R := bar_congr fun w hw => by
    change Chart.prependSlot (E := V) r _ _ = Chart.prependSlot (E := V) r _ _
    rw [LocalMetric.covT_congr (P := P.toLocalMetric) hF.bar_eq hw]
  -- the derivative of the array
  have h₁ : P.DP (P.nab F) q (Z q) (Fin.cons a m : Fin (r+1) → V) =
      P.toLocalMetric.second F q (Z q) a m + P.toLocalMetric.covT F q ((P.jet q).nor (Z q) a) m +
        ∑ i, P.toLocalMetric.covT F q a (update m i ((P.jet q).nor (Z q) (m i))) := by
    rw [DP_eq hF.nab hq,pull_eq _ hM,LocalMetric.covT_congr (P := P.toLocalMetric) hN hq,
      covT_bar hG hq (Z q) hM,LocalMetric.covT_grad hF.smooth hq,Fin.sum_univ_succ,add_assoc]
    refine congrArg _ (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_))
    · rw [Fin.cons_zero,Fin.update_cons_zero]
      rfl
    · rw [Fin.cons_succ,← Fin.cons_update]
      rfl
  -- the array of the derivative
  let K : V × Θ → V [×r]→L[ℝ] ℝ := fun w => P.toLocalMetric.covT F w (Z w)
  have hK : EqOn (fun w => P.DP F w (Z w)) (P.bar K) P.R := fun w hw => DP_eq hF hw (Z w)
  have h₂ : P.nab (fun w => P.DP F w (Z w)) q (Fin.cons a m : Fin (r+1) → V) =
      P.toLocalMetric.second F q a (Z q) m + P.toLocalMetric.covT F q (P.cov Z q a) m +
        ∑ i, P.toLocalMetric.covT F q (Z q) (update m i ((P.jet q).nor a (m i))) := by
    rw [nab_apply,Fin.cons_zero,Fin.tail_cons,ha,DP_eq (hF.DP hZ) hq,pull_eq _ hm,
      LocalMetric.covT_congr (P := P.toLocalMetric) hK hq,covT_bar (hcov.apply hZ) hq a hm,
      LocalMetric.covT_along hF.smooth hZ hq,add_apply]
  have h₃ : P.toLocalMetric.second F q (Z q) a m - P.toLocalMetric.second F q a (Z q) m =
      -∑ i, F q (update m i (P.Rop q.1 (Z q) a (m i))) := by
    rw [← sub_apply,LocalMetric.second_sub hF.smooth hq,neg_apply,slotAction_apply]
  have h₄ (X Y : V) (i : Fin r) : P.toLocalMetric.covT F q X (update m i ((P.jet q).nor Y (m i))) =
      F q (update m i ((P.jet q).adj X ((P.jet q).nor Y (m i)))) :=
    covT_normal hF hq X m i (hL.proj_nor Y (m i))
  have h₅ : ∑ i, F q (update m i (P.Rop q.1 (Z q) a (m i) +
      ((P.jet q).adj (Z q) ((P.jet q).nor a (m i)) -
        (P.jet q).adj a ((P.jet q).nor (Z q) (m i))))) =
      ∑ i, F q (update m i (P.Rop q.1 (Z q) a (m i))) +
        (∑ i, F q (update m i ((P.jet q).adj (Z q) ((P.jet q).nor a (m i)))) -
          ∑ i, F q (update m i ((P.jet q).adj a ((P.jet q).nor (Z q) (m i))))) := by
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [ContinuousMultilinearMap.map_update_add,ContinuousMultilinearMap.map_update_sub]
  rw [h₁,h₂,h₅]
  simp only [h₄,map_sub,sub_apply]
  linarith [h₃]

end Curvature.Optical.AngularGeometry.LocalOptics
