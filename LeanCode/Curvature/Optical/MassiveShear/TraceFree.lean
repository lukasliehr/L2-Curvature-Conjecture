import Curvature.Optical.MassiveShear.ContractRule

/-!
# Projected derivatives and the symmetric trace-free part

For the block statement of `st:a19-massive-shear:commutators`. The screen metric has vanishing
projected derivatives, since the derivative of the projection has normal values. Together with the
contraction rule this gives the commutation with the symmetric trace-free part.
-/

open Filter Set Module
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Chart (Form Lin slotAction slotAction_apply)
open Function (update)

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {r : ℕ}

/-- The exchange of the two slots. -/
def swap (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (V [×2]→L[ℝ] ℝ) →L[ℝ] V [×2]→L[ℝ] ℝ :=
  two.comp ((ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    untwo)

theorem swap_apply (T : V [×2]→L[ℝ] ℝ) (m : Fin 2 → V) : swap V T m = T ![m 1,m 0] := by
  change untwo T (m 1) (m 0) = _
  rw [untwo_apply]

theorem swap_pull (A : V →L[ℝ] V) (T : V [×2]→L[ℝ] ℝ) :
    swap V (pull A T) = pull A (swap V T) := by
  ext m
  rw [swap_apply,pull_apply,pull_apply,swap_apply]
  refine congrArg T (funext fun i => ?_)
  fin_cases i <;> rfl

theorem swap_action (A : V →L[ℝ] V) (T : V [×2]→L[ℝ] ℝ) :
    slotAction (E := V) 2 A (swap V T) = swap V (slotAction (E := V) 2 A T) := by
  ext m
  rw [slotAction_apply,swap_apply,slotAction_apply,Fin.sum_univ_two,Fin.sum_univ_two,swap_apply,
    swap_apply,add_comm]
  refine congrArg₂ (· + ·) (congrArg T (funext fun i => ?_)) (congrArg T (funext fun i => ?_)) <;>
    fin_cases i <;> simp

theorem stf_pull (A : V →L[ℝ] V) {G G' : V [×2]→L[ℝ] ℝ} (h' : pull A G' = 0) (h : pull A G = G)
    (T : V [×2]→L[ℝ] ℝ) (a c : ℝ) :
    pull A ((2⁻¹ : ℝ) • (T + swap V T - (a • G + c • G'))) =
      (2⁻¹ : ℝ) • (pull A T + swap V (pull A T) - a • G) := by
  ext m
  have h₁ : G' (fun i => A (m i)) = 0 := DFunLike.congr_fun h' m
  have h₂ : G (fun i => A (m i)) = G m := DFunLike.congr_fun h m
  rw [swap_pull,pull_apply]
  simp only [smul_apply,sub_apply,add_apply,pull_apply,h₁,h₂,smul_zero,add_zero]

namespace Jet

variable [FiniteDimensional ℝ V] (j : Jet V)

/-- The symmetric trace-free part of a screen tensor of rank two. -/
def stf (T : V [×2]→L[ℝ] ℝ) : V [×2]→L[ℝ] ℝ :=
  (2⁻¹ : ℝ) • (T + swap V T - contr j.g 0 0 T ![] • two j.gamma)

theorem stf_sub (T T' : V [×2]→L[ℝ] ℝ) : j.stf (T - T') = j.stf T - j.stf T' := by
  simp only [stf,map_sub,sub_apply]
  module

end Jet

namespace LocalOptics

variable [FiniteDimensional ℝ V] [CompleteSpace V] {P : LocalOptics V Θ} {q : V × Θ} (ϑ : Θ)
    {F : V × Θ → V [×2]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ V] in
theorem screen_gamma : P.Screen (fun q => two (P.jet q).gamma) :=
  .of_smooth (F := fun q => two (P.g q.1)) (Patch.Smooth.clm two P.toLocalMetric.smooth_metric)

omit [FiniteDimensional ℝ V] in
/-- `D^P γ = 0`. -/
theorem DP_gamma (hq : q ∈ P.R) (X : V) : P.DP (fun q => two (P.jet q).gamma) q X = 0 := by
  have hL := laws hq
  have hs : P.Smooth (fun q => two (P.g q.1)) :=
    Patch.Smooth.clm two P.toLocalMetric.smooth_metric
  ext m
  rw [DP_eq screen_gamma hq,pull_apply]
  have h := covT_bar (P := P) hs hq X (m := fun i => P.proj q (m i)) fun i => proj_proj hq _
  refine h.trans ?_
  have hn (X Y Z : V) : P.g q.1 ((P.jet q).nor X Y) (P.proj q Z) = 0 := by
    have h₀ : (P.jet q).g ((P.jet q).proj ((P.jet q).nor X Y)) Z = 0 := by
      rw [hL.proj_nor,map_zero,zero_apply]
    exact (hL.proj_symm _ _).symm.trans h₀
  have hn' (X Y Z : V) : P.g q.1 (P.proj q Z) ((P.jet q).nor X Y) = 0 :=
    (hL.symm _ _).trans (hn X Y Z)
  have hc := LocalMetric.compatible_const (P := P.toLocalMetric) hq X (P.proj q (m 0))
    (P.proj q (m 1))
  have hD : P.toLocalMetric.D (fun q => two (P.g q.1)) q X = two (fderivWithin ℝ P.g P.S q.1 X) :=
    congrArg (fun A => A X) (Patch.D_map two P.toLocalMetric.smooth_metric hq)
  rw [LocalMetric.covT_apply,hD,Fin.sum_univ_two,Fin.sum_univ_two]
  simp only [two_apply,Function.update_self,Function.update_of_ne (zero_ne_one' (Fin 2)),
    Function.update_of_ne (one_ne_zero' (Fin 2)),hn,hn',hc]
  rw [add_zero,add_zero,sub_self]
  rfl

omit [FiniteDimensional ℝ V] in
/-- `𝔡γ = 0`. -/
theorem dang_gamma (hq : q ∈ P.R) : P.dang ϑ (fun q => two (P.jet q).gamma) q = 0 := by
  have hL := laws hq
  ext m
  rw [dang_eq ϑ screen_gamma hq,pull_apply,← Patch.dot_eval_const ϑ screen_gamma.smooth hq]
  have h := LocalMetric.dot_pair (P := P.toLocalMetric) ϑ
    (smooth_proj.at (P.proj q (m 0))) (smooth_proj.at (P.proj q (m 1))) hq
  refine h.trans ?_
  rw [Patch.dot_at ϑ smooth_proj hq,Patch.dot_at ϑ smooth_proj hq,dot_proj_screen ϑ hq,
    dot_proj_screen ϑ hq]
  have h₁ (X : V) : P.g q.1 (P.N q) (P.proj q (P.proj q X)) = 0 :=
    (hL.symm _ _).trans (hL.pair_N _)
  have h₂ (X : V) : P.g q.1 (P.proj q (P.proj q X)) (P.N q) = 0 := hL.pair_N _
  simp only [map_smul,smul_apply,h₁,h₂,smul_zero,add_zero]
  rfl

omit [FiniteDimensional ℝ V] [CompleteSpace V] in
theorem Screen.swap (hF : P.Screen F) : P.Screen (fun q => swap V (F q)) where
  smooth := Patch.Smooth.clm _ hF.smooth
  bar_eq q hq := by
    conv_rhs => rw [← hF.bar_eq q hq]
    exact (swap_pull (P.proj q) (F q)).symm

/-- The trace of a screen tensor of rank two. -/
def tr (P : LocalOptics V Θ) (F : V × Θ → V [×2]→L[ℝ] ℝ) (q : V × Θ) : ℝ := P.contract 0 0 F q ![]

theorem smooth_tr (hF : P.Screen F) : P.Smooth (P.tr F) :=
  Patch.Smooth.eval (Y := fun i _ => (![] : Fin 0 → V) i) (screen_contract 0 0 hF).smooth
    fun i => i.elim0

theorem Screen.stf (hF : P.Screen F) : P.Screen (fun q => (P.jet q).stf (F q)) where
  smooth := (Patch.Smooth.const (2⁻¹ : ℝ)).smul ((hF.smooth.add hF.swap.smooth).sub
    ((smooth_tr hF).smul screen_gamma.smooth))
  bar_eq q hq := by
    have h₁ : pull (P.proj q) (F q) = F q := hF.bar_eq q hq
    have h₂ : pull (P.proj q) (AngularGeometry.swap V (F q)) = AngularGeometry.swap V (F q) :=
      hF.swap.bar_eq q hq
    have h₃ : pull (P.proj q) (two (P.jet q).gamma) = two (P.jet q).gamma :=
      screen_gamma.bar_eq q hq
    change pull (P.proj q) ((P.jet q).stf (F q)) = _
    ext m
    have h (T : V [×2]→L[ℝ] ℝ) (hT : pull (P.proj q) T = T) : T (fun i => P.proj q (m i)) = T m :=
      DFunLike.congr_fun hT m
    rw [pull_apply]
    simp only [Jet.stf,smul_apply,sub_apply,add_apply,h _ h₁,h _ h₂,h _ h₃]

variable {ι : Type*} [Fintype ι] {e : ι → V}

/-- `D^P_X` commutes with the symmetric trace-free part. -/
theorem DP_stf (hF : P.Screen F) (hq : q ∈ P.R)
    (he : ∀ X, P.proj q X = ∑ A, P.g q.1 X (e A) • e A) (hfix : ∀ A, P.proj q (e A) = e A)
    (X : V) : P.DP (fun q => (P.jet q).stf (F q)) q X = (P.jet q).stf (P.DP F q X) := by
  have hG := DP_gamma (P := P) hq X
  rw [DP_eq screen_gamma hq] at hG
  have ha := smooth_tr hF
  have hd : P.toLocalMetric.D (P.tr F) q X = contr (P.g q.1) 0 0 (P.DP F q X) ![] := by
    rw [← DP_contract 0 0 hF hq he hfix X,DP_eq (screen_contract 0 0 hF) hq,pull_apply,
      LocalMetric.covT_apply]
    refine (Patch.D_eval_const (screen_contract 0 0 hF).smooth hq X ![]).trans ?_
    simp only [Finset.univ_eq_empty,Finset.sum_empty,sub_zero]
    exact congrArg _ (funext fun i => i.elim0)
  have hsG := screen_gamma (P := P)
  have hF' := hF.swap
  have hD : P.toLocalMetric.D (fun q => (P.jet q).stf (F q)) q X =
      (2⁻¹ : ℝ) • (P.toLocalMetric.D F q X + AngularGeometry.swap V (P.toLocalMetric.D F q X) -
        (P.toLocalMetric.D (P.tr F) q X • two (P.jet q).gamma +
          P.tr F q • P.toLocalMetric.D (fun q => two (P.jet q).gamma) q X)) := by
    have h₁ := Patch.D_smul (.const (2⁻¹ : ℝ)) ((hF.smooth.add hF'.smooth).sub
      (ha.smul hsG.smooth)) hq X
    have h₂ := Patch.D_sub (hF.smooth.add hF'.smooth) (ha.smul hsG.smooth) hq
    have h₃ := Patch.D_add hF.smooth hF'.smooth hq
    have h₄ := Patch.D_map (AngularGeometry.swap V) hF.smooth hq
    have h₅ := Patch.D_smul ha hsG.smooth hq X
    rw [Patch.D_const,zero_apply,zero_smul,zero_add,h₂,sub_apply,h₃,add_apply,h₄,h₅] at h₁
    exact h₁
  have hc : P.toLocalMetric.covT (fun q => (P.jet q).stf (F q)) q X =
      (2⁻¹ : ℝ) • (P.toLocalMetric.covT F q X +
        AngularGeometry.swap V (P.toLocalMetric.covT F q X) -
        (P.toLocalMetric.D (P.tr F) q X • two (P.jet q).gamma +
          P.tr F q • P.toLocalMetric.covT (fun q => two (P.jet q).gamma) q X)) := by
    have hu (H : V × Θ → V [×2]→L[ℝ] ℝ) : P.toLocalMetric.covT H q X =
      P.toLocalMetric.D H q X - slotAction (E := V) 2 (P.Γ q.1 X) (H q) := rfl
    rw [hu,hu,hu,hD]
    simp only [Jet.stf,map_smul,map_sub,map_add,swap_action]
    change _ - _ • (_ + _ - P.tr F q • _) = _
    module
  rw [DP_eq hF.stf hq,hc,hd,DP_eq hF hq,Jet.stf]
  refine (stf_pull (P.proj q) hG (hsG.bar_eq q hq) _ _ _).trans ?_
  rfl

/-- `𝔡` commutes with the symmetric trace-free part. -/
theorem dang_stf (hF : P.Screen F) (hq : q ∈ P.R) :
    P.dang ϑ (fun q => (P.jet q).stf (F q)) q = (P.jet q).stf (P.dang ϑ F q) := by
  have hG := dang_gamma (P := P) ϑ hq
  rw [dang_eq ϑ screen_gamma hq] at hG
  have ha := smooth_tr hF
  have hd : dot ϑ (P.tr F) q = contr (P.g q.1) 0 0 (P.dang ϑ F q) ![] := by
    have h := dang_contract ϑ 0 0 hF hq
    rw [dang_eq ϑ (screen_contract 0 0 hF) hq] at h
    change _ = P.contract 0 0 (P.dang ϑ F) q ![]
    rw [← h,pull_apply]
    refine (Patch.dot_eval_const ϑ (screen_contract 0 0 hF).smooth hq ![]).trans ?_
    exact congrArg _ (funext fun i => i.elim0)
  have hsG := screen_gamma (P := P)
  have hF' := hF.swap
  have hD : dot ϑ (fun q => (P.jet q).stf (F q)) q =
      (2⁻¹ : ℝ) • (dot ϑ F q + AngularGeometry.swap V (dot ϑ F q) -
        (dot ϑ (P.tr F) q • two (P.jet q).gamma +
          P.tr F q • dot ϑ (fun q => two (P.jet q).gamma) q)) := by
    have h₁ := Patch.dot_smul ϑ (.const (2⁻¹ : ℝ)) ((hF.smooth.add hF'.smooth).sub
      (ha.smul hsG.smooth)) hq
    have h₂ := Patch.dot_sub ϑ (hF.smooth.add hF'.smooth) (ha.smul hsG.smooth) hq
    have h₃ := Patch.dot_add ϑ hF.smooth hF'.smooth hq
    have h₄ := Patch.dot_map ϑ (AngularGeometry.swap V) hF.smooth hq
    have h₅ := Patch.dot_smul ϑ ha hsG.smooth hq
    rw [Patch.dot_const,zero_smul,zero_add,h₂,h₃,h₄,h₅] at h₁
    exact h₁
  rw [dang_eq ϑ hF.stf hq,hD,hd,dang_eq ϑ hF hq,Jet.stf]
  refine (stf_pull (P.proj q) hG (hsG.bar_eq q hq) _ _ _).trans ?_
  rfl

end LocalOptics
end Curvature.Optical.AngularGeometry
