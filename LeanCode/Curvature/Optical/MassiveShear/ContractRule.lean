import Curvature.Optical.MassiveShear.SpatialCommutator
import Curvature.Optical.AngularGeometry.Contract

/-!
# Projected derivatives and contractions

For the block statement of `st:a19-massive-shear:commutators`. The covariant derivative commutes
with every contraction by the metric. A derivative of a screen tensor has no entry with two normal
slots which are both `T` or both `N`, so the projected derivative commutes with the screen
contraction.
-/

open Filter Set Module
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Chart (Form Lin)
open Function (update)

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {r : ℕ}

/-- A linear map may be moved from a basis to its dual basis. -/
theorem trace_move (B : V →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) (G : V →L[ℝ] V) :
    ∑ a, B (finBasis ℝ V a) (((finBasis ℝ V).coord a).toContinuousLinearMap.comp G) =
      ∑ a, B (G (finBasis ℝ V a)) ((finBasis ℝ V).coord a).toContinuousLinearMap := by
  set E := finBasis ℝ V with hE
  have h₁ (a) : ((E.coord a).toContinuousLinearMap.comp G : V →L[ℝ] ℝ) =
      ∑ c, E.repr (G (E c)) a • (E.coord c).toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun X => ?_
    simp only [ContinuousLinearMap.comp_apply,_root_.sum_apply,smul_apply,smul_eq_mul]
    change E.repr (G X) a = ∑ c, E.repr (G (E c)) a * E.repr X c
    conv_lhs => rw [← E.sum_repr X]
    simp only [map_sum,map_smul,Finsupp.coe_finsetSum,Finset.sum_apply,Finsupp.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  simp only [h₁,map_sum,map_smul,smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_rhs => rw [← E.sum_repr (G (E c))]
  simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,smul_eq_mul]

namespace LocalMetric

variable [CompleteSpace V] {P : LocalMetric V Θ} {q : V × Θ} {F : V × Θ → V [×(r+2)]→L[ℝ] ℝ}
    (i : Fin (r+2)) (j : Fin (r+1))

/-- The dual basis vectors of the metric at a point of the patch. -/
private def raise (P : LocalMetric V Θ) (a : V →L[ℝ] ℝ) (q : V × Θ) : V := (P.g q.1).inverse a

omit [FiniteDimensional ℝ V] in
private theorem smooth_raise (a : V →L[ℝ] ℝ) : P.Smooth (P.raise a) :=
  (Patch.Smooth.lift P.smooth_inverse).at a

omit [FiniteDimensional ℝ V] in
/-- The derivative of the dual of a constant covector. -/
private theorem cov_raise (hq : q ∈ P.R) (a : V →L[ℝ] ℝ) (X : V) :
    P.cov (P.raise a) q X = -(P.g q.1).inverse (a.comp (P.Γ q.1 X)) := by
  refine (P.invertible _ hq.1).injective (ContinuousLinearMap.ext fun Z => ?_)
  have h := compatible (smooth_raise (P := P) a) (.const Z) hq X
  have he : P.D (fun q => P.g q.1 (P.raise a q) Z) q = 0 := by
    rw [LocalMetric.D,Patch.D_congr (f' := fun _ => a Z) (fun w hw => by
      change P.g w.1 ((P.g w.1).inverse a) Z = _
      rw [(P.invertible _ hw.1).self_apply_inverse]) hq,Patch.D_const]
  rw [he,zero_apply,cov_const] at h
  have h' : P.g q.1 (P.raise a q) (P.Γ q.1 X Z) = a (P.Γ q.1 X Z) := by
    change P.g q.1 ((P.g q.1).inverse a) _ = _
    rw [(P.invertible _ hq.1).self_apply_inverse]
  rw [h'] at h
  rw [map_neg,(P.invertible _ hq.1).self_apply_inverse,neg_apply,ContinuousLinearMap.comp_apply]
  linarith

theorem smooth_contr (hF : P.Smooth F) : P.Smooth (fun q => contr (P.g q.1) i j (F q)) := by
  have h2 (a) : P.Smooth (fun q => slots i j (finBasis ℝ V a)
      (P.raise ((finBasis ℝ V).coord a).toContinuousLinearMap q) (F q)) := by
    have h1 : P.Smooth (fun q => curry V i (F q)) := Patch.Smooth.clm
      (F := V [×(r+2)]→L[ℝ] ℝ) (G := V →L[ℝ] V [×(r+1)]→L[ℝ] ℝ) (curry V i) hF
    have h1' : P.Smooth (fun q => curry V j (curry V i (F q) (finBasis ℝ V a))) :=
      Patch.Smooth.clm (F := V [×(r+1)]→L[ℝ] ℝ) (G := V →L[ℝ] V [×r]→L[ℝ] ℝ) (curry V j)
        (h1.at (finBasis ℝ V a))
    exact h1'.apply (smooth_raise _)
  refine Patch.Smooth.congr (Patch.Smooth.sum (s := Finset.univ) fun a _ => h2 a) fun q _ => ?_
  rw [contr,_root_.sum_apply]
  rfl

/-- The covariant derivative commutes with the contraction of any two slots. -/
theorem covT_contr (hF : P.Smooth F) (hq : q ∈ P.R) (X : V) :
    P.covT (fun q => contr (P.g q.1) i j (F q)) q X = contr (P.g q.1) i j (P.covT F q X) := by
  ext m
  set E := finBasis ℝ V with hE
  let e (a) : V →L[ℝ] ℝ := (E.coord a).toContinuousLinearMap
  let Y (a) (k : Fin (r+2)) (q : V × Θ) : V :=
    (i.insertNth (E a) (j.insertNth (P.raise (e a) q) m) : Fin (r+2) → V) k
  have hi (a) : Y a i = fun _ => E a := funext fun q => Fin.insertNth_apply_same ..
  have hj (a) : Y a (i.succAbove j) = P.raise (e a) := funext fun q => by
    change (i.insertNth _ _ : Fin (r+2) → V) _ = _
    rw [Fin.insertNth_apply_succAbove,Fin.insertNth_apply_same]
  have hk (a) (k : Fin r) : Y a (i.succAbove (j.succAbove k)) = fun _ => m k := funext fun q => by
    change (i.insertNth _ _ : Fin (r+2) → V) _ = _
    rw [Fin.insertNth_apply_succAbove,Fin.insertNth_apply_succAbove]
  have hY (a) (k : Fin (r+2)) : P.Smooth (Y a k) := by
    refine Fin.succAboveCases i ?_ (fun k => ?_) k
    · rw [hi]; exact .const _
    · refine Fin.succAboveCases j ?_ (fun k => ?_) k
      · rw [hj]; exact smooth_raise _
      · rw [hk]; exact .const _
  have hv (F : V × Θ → V [×(r+2)]→L[ℝ] ℝ) (q : V × Θ) (m' : Fin r → V) :
      contr (P.g q.1) i j (F q) m' = ∑ a, F q (i.insertNth (E a)
        (j.insertNth (P.raise (e a) q) m') : Fin (r+2) → V) := by rw [contr_apply]; rfl
  have hs := smooth_contr (P := P) i j hF
  let A : Form V := pairForm (F q) i j m
  have hterm (a) : P.D (fun q => F q (fun k => Y a k q)) q X =
      P.covT F q X (fun k => Y a k q) + (A (P.Γ q.1 X (E a)) (P.raise (e a) q) +
        (A (E a) (P.cov (P.raise (e a)) q X) + ∑ k, F q (i.insertNth (E a)
          (j.insertNth (P.raise (e a) q) (update m k (P.Γ q.1 X (m k)))) : Fin (r+2) → V))) := by
    rw [eval_rule hF (hY a) hq X,Fin.sum_univ_succAbove _ i,Fin.sum_univ_succAbove _ j]
    have hu : (fun k => Y a k q) =
        (i.insertNth (E a) (j.insertNth (P.raise (e a) q) m) : Fin (r+2) → V) := rfl
    refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_
      (Finset.sum_congr rfl fun k _ => ?_)))
    · rw [hi,cov_const,hu,Fin.update_insertNth]
      rfl
    · rw [hj,hu,← Fin.insertNth_update,Fin.update_insertNth]
      rfl
    · rw [hk,cov_const,hu,← Fin.insertNth_update,← Fin.insertNth_update]
  have hz : ∑ a, (A (P.Γ q.1 X (E a)) (P.raise (e a) q) +
      A (E a) (P.cov (P.raise (e a)) q X)) = 0 := by
    let B : V →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ((ContinuousLinearMap.compL ℝ (V →L[ℝ] ℝ) V ℝ).flip (P.g q.1).inverse).comp A
    have h := trace_move B (P.Γ q.1 X)
    have h₁ (a) : A (E a) (P.cov (P.raise (e a)) q X) = -B (E a) ((e a).comp (P.Γ q.1 X)) := by
      rw [cov_raise hq,map_neg]
      rfl
    simp only [h₁]
    rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,h]
    exact add_neg_cancel _
  rw [covT_apply,LocalMetric.D,← Patch.D_eval_const hs hq,
    Patch.D_congr (fun w _ => hv F w m) hq,Patch.D_sum (fun a _ => hF.eval (hY a)) hq,
    _root_.sum_apply]
  change ∑ a, P.D (fun q => F q (fun k => Y a k q)) q X - _ = contr (P.g q.1) i j (P.covT F q X) m
  simp only [hterm,hv F q]
  rw [hv (fun q => P.covT F q X) q m,Finset.sum_add_distrib,
    Finset.sum_comm (s := (Finset.univ : Finset (Fin r)))]
  simp only [← add_assoc]
  rw [Finset.sum_add_distrib,hz,zero_add]
  exact add_sub_cancel_right _ _

end LocalMetric

namespace LocalOptics

variable [CompleteSpace V] {P : LocalOptics V Θ} {q : V × Θ}
    {F : V × Θ → V [×(r+2)]→L[ℝ] ℝ} (i : Fin (r+2)) (j : Fin (r+1))

/-- The trace of a form in a frame of the screen and the two normal vectors. -/
theorem trace_split {ι : Type*} [Fintype ι] {e : ι → V} (hq : q ∈ P.R)
    (he : ∀ X, P.proj q X = ∑ A, P.g q.1 X (e A) • e A) (hfix : ∀ A, P.proj q (e A) = e A)
    (A : Form V) : trace (P.g q.1) A =
      ∑ c, A (e c) (e c) - A (P.jet q).T (P.jet q).T + A (P.jet q).N (P.jet q).N := by
  have hL := laws hq
  let A' : Form V := A.comp (P.proj q)
  have h₁ : trace (P.g q.1) A' = ∑ c, A (e c) (e c) := by
    have h (X Y : V) : A' (P.proj q X) Y = A' X Y :=
      congrArg (fun Z => A Z Y) (show P.proj q (P.proj q X) = P.proj q X from proj_proj hq X)
    rw [trace_eq (g := P.g q.1) hL.invertible hL.symm he h]
    exact Finset.sum_congr rfl fun c _ => congrArg (fun Z => A Z (e c)) (hfix c)
  have h₂ (X Y : V) : A X Y = A' X Y - P.g q.1 X (P.jet q).T * A (P.jet q).T Y +
      P.g q.1 X (P.jet q).N * A (P.jet q).N Y := by
    conv_lhs => rw [Jet.Laws.split (j := P.jet q) X]
    simp only [map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul]
    rfl
  have hT := trace_left (g := P.g q.1) hL.invertible hL.symm (P.jet q).T (A (P.jet q).T)
  have hN := trace_left (g := P.g q.1) hL.invertible hL.symm (P.jet q).N (A (P.jet q).N)
  rw [← h₁,← hT,← hN,trace,trace,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => h₂ _ _

/-- The projected derivative commutes with the contraction of two slots of a screen tensor. -/
theorem DP_contract {ι : Type*} [Fintype ι] {e : ι → V} (hF : P.Screen F) (hq : q ∈ P.R)
    (he : ∀ X, P.proj q X = ∑ A, P.g q.1 X (e A) • e A) (hfix : ∀ A, P.proj q (e A) = e A)
    (X : V) : P.DP (P.contract i j F) q X = contr (P.g q.1) i j (P.DP F q X) := by
  have hL := laws hq
  have hc : P.toLocalMetric.covT (P.contract i j F) q X =
      contr (P.g q.1) i j (P.toLocalMetric.covT F q X) :=
    LocalMetric.covT_contr (P := P.toLocalMetric) i j hF.smooth hq X
  have hz {H : V} (hH : P.proj q H = 0) (m : Fin r → V) :
      pairForm (P.toLocalMetric.covT F q X) i j m H H = 0 := by
    have h := covT_normal hF hq X (i.insertNth 0 (j.insertNth H m) : Fin (r+2) → V) i hH
    have hu : (update (i.insertNth 0 (j.insertNth H m) : Fin (r+2) → V) i
        ((P.jet q).adj X H)) (i.succAbove j) = H := by
      rw [Function.update_of_ne (Fin.succAbove_ne i j),Fin.insertNth_apply_succAbove,
        Fin.insertNth_apply_same]
    rw [Fin.update_insertNth] at h
    rw [pairForm_apply,h,← Function.update_eq_self (i.succAbove j) (update _ i _),hu]
    exact hF.zero hq _ _ hH
  ext m
  rw [DP_eq (screen_contract i j hF) hq,hc,pull_apply,contr_apply,contr_apply,
    trace_split hq he hfix,trace_split hq he hfix,DP_eq hF hq,hz (H := (P.jet q).T) (proj_T hq),
    hz (H := (P.jet q).N) (proj_N hq)]
  have hp (Y Z : V) : pairForm (pull (P.proj q) (P.toLocalMetric.covT F q X)) i j m Y Z =
      pairForm (P.toLocalMetric.covT F q X) i j (fun i => P.proj q (m i)) (P.proj q Y)
        (P.proj q Z) := by
    refine congrArg (P.toLocalMetric.covT F q X) (funext fun k => ?_)
    refine Fin.succAboveCases i ?_ (fun k => ?_) k
    · simp only [Fin.insertNth_apply_same]
      rfl
    · refine Fin.succAboveCases j ?_ (fun k => ?_) k <;>
        simp only [Fin.insertNth_apply_succAbove,Fin.insertNth_apply_same] <;> rfl
  have hT : P.proj q (P.jet q).T = 0 := proj_T hq
  have hN : P.proj q (P.jet q).N = 0 := proj_N hq
  simp only [hp,hfix,hT,hN,map_zero]

end LocalOptics
end Curvature.Optical.AngularGeometry
