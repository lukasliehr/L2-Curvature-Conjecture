import Curvature.Optical.AngularGeometry.Normal
import Curvature.Optical.AngularGeometry.Riemann

/-!
# Outgoing equations for the null second form and the torsion

The Riccati equation and the outgoing torsion equation used in
`st:first-angular:CZ-lemma`, for a positive optical family and including the caps. Both
come from the Ricci identity for `L`. The derivative of a screen vector along `L` has
the normal part `-U(Y)L`, which is annihilated in each evaluation.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.LocalOptics

open Chart (Form Lin)

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (P : LocalOptics V Θ) {q : V × Θ}
    {A : V × Θ → Form V} {a : V × Θ → V →L[ℝ] ℝ} {Y Z : V × Θ → V}

/-- The outgoing curvature `α(X,Y) = R(L,X,L,Y)` on projected slots. -/
def alpha (q : V × Θ) : Form V :=
  ((ContinuousLinearMap.compL ℝ V V ℝ ((P.g q.1).flip (P.L q))).comp
    (P.Rop q.1 (P.L q))).bilinearComp (P.proj q) (P.proj q)

/-- The curvature `β(X) = ½R(X,L,B,L)` on the projected slot. -/
def beta (q : V × Θ) : V →L[ℝ] ℝ :=
  (1/2 : ℝ) • (((P.g q.1).flip (P.B q)).comp
    (((P.Rop q.1).flip (P.L q)).flip (P.L q))).comp (P.proj q)

/-- The curvature `ρ = ¼R(B,L,B,L)`. -/
def rho (q : V × Θ) : ℝ := (1/4) * P.four q.1 (P.B q) (P.L q) (P.B q) (P.L q)

variable {P}

theorem alpha_apply (q : V × Θ) (X Y : V) : P.alpha q X Y =
    P.four q.1 (P.L q) (P.proj q X) (P.L q) (P.proj q Y) := rfl

theorem beta_apply (q : V × Θ) (X : V) : P.beta q X =
    (1/2) * P.four q.1 (P.proj q X) (P.L q) (P.B q) (P.L q) := rfl

theorem eval_two (hA : P.Smooth A) (hY : P.Smooth Y) (hZ : P.Smooth Z) (hq : q ∈ P.R) (X : V) :
    P.D (fun q => A q (Y q) (Z q)) q X =
      P.toLocalMetric.covT (fun q => two (A q)) q X ![Y q,Z q] +
        A q (P.cov Y q X) (Z q) + A q (Y q) (P.cov Z q X) := by
  have hd : P.D (fun q => two (A q)) q X ![Y q,Z q] = P.D A q X (Y q) (Z q) := by
    rw [D,Patch.D_map two hA hq]
    rfl
  rw [D,Patch.D_apply₂ hA hY hZ hq,LocalMetric.covT_apply,Fin.sum_univ_two,LocalMetric.D,
    show P.toPatch.D (fun q => two (A q)) q X ![Y q,Z q] = _ from hd]
  change _ = P.D A q X (Y q) (Z q) - (A q (P.Γ q.1 X (Y q)) (Z q) + A q (Y q) (P.Γ q.1 X (Z q))) +
    A q (P.D Y q X + P.Γ q.1 X (Y q)) (Z q) + A q (Y q) (P.D Z q X + P.Γ q.1 X (Z q))
  rw [map_add,map_add,add_apply]
  ring

theorem eval_one (ha : P.Smooth a) (hY : P.Smooth Y) (hq : q ∈ P.R) (X : V) :
    P.D (fun q => a q (Y q)) q X =
      P.toLocalMetric.covT (fun q => one (a q)) q X ![Y q] + a q (P.cov Y q X) := by
  have hd : P.D (fun q => one (a q)) q X ![Y q] = P.D a q X (Y q) := by
    rw [D,Patch.D_map one ha hq]
    rfl
  rw [D,Patch.D_apply ha hY hq,LocalMetric.covT_apply,Fin.sum_univ_one,LocalMetric.D,
    show P.toPatch.D (fun q => one (a q)) q X ![Y q] = _ from hd]
  change _ = P.D a q X (Y q) - a q (P.Γ q.1 X (Y q)) + a q (P.D Y q X + P.Γ q.1 X (Y q))
  rw [map_add]
  ring

variable [CompleteSpace V]

theorem row_time (hq : q ∈ P.R) : P.cov P.Tq q (P.L q) =
    -(P.jet q).d • P.N q - P.sharp q (P.jet q).U := by
  have h := (laws hq).time_along
  rwa [jet_L] at h

theorem row_T (hq : q ∈ P.R) : P.cov P.L q (P.T q.1) =
    (P.jet q).qn • P.L q + P.sharp q (P.jet q).zeta := by
  have h := (laws hq).along_T
  rwa [jet_L] at h

/-- The normal part of the outgoing derivative of a screen vector is `-U(Y)L`. -/
theorem cov_screen (hY : P.Smooth Y) (hs : ∀ q ∈ P.R, P.proj q (Y q) = Y q) (hq : q ∈ P.R) :
    P.cov Y q (P.L q) = P.proj q (P.cov Y q (P.L q)) - (P.jet q).U (Y q) • P.L q := by
  have hL := laws hq
  have hT0 : P.g q.1 (Y q) (P.T q.1) = 0 := by rw [← hs q hq]; exact hL.pair_T (Y q)
  have hN0 : P.g q.1 (Y q) (P.N q) = 0 := by rw [← hs q hq]; exact hL.pair_N (Y q)
  have hU : P.g q.1 (Y q) (P.sharp q (P.jet q).U) = (P.jet q).U (Y q) := by
    rw [P.symm _ hq.1]; exact hL.sharp_pair _ _
  have hT : P.g q.1 (P.cov Y q (P.L q)) (P.T q.1) = (P.jet q).U (Y q) := by
    have h := LocalMetric.compatible (P := P.toLocalMetric) hY smooth_Tq hq (P.L q)
    rw [show P.toLocalMetric.D (fun q => P.g q.1 (Y q) (P.Tq q)) q = 0 by
        rw [LocalMetric.D,Patch.D_congr (f' := fun _ => (0:ℝ)) (fun w hw => by
          rw [← hs w hw]; exact (laws hw).pair_T (Y w)) hq,Patch.D_const],zero_apply,
      show P.toLocalMetric.cov P.Tq q (P.L q) = _ from row_time hq,map_sub,map_smul,hN0,hU,
      smul_zero,zero_sub] at h
    change 0 = P.g q.1 (P.cov Y q (P.L q)) (P.T q.1) + _ at h
    linarith
  have hN : P.g q.1 (P.cov Y q (P.L q)) (P.N q) = -(P.jet q).U (Y q) := by
    have h := LocalMetric.compatible (P := P.toLocalMetric) hY smooth_N hq (P.L q)
    rw [show P.toLocalMetric.D (fun q => P.g q.1 (Y q) (P.N q)) q = 0 by
        rw [LocalMetric.D,Patch.D_congr (f' := fun _ => (0:ℝ)) (fun w hw => by
          rw [← hs w hw]; exact (laws hw).pair_N (Y w)) hq,Patch.D_const],zero_apply,
      show P.toLocalMetric.cov P.N q (P.L q) = _ from row_normal hq,map_sub,map_smul,hT0,hU,
      smul_zero,sub_zero] at h
    change 0 = P.g q.1 (P.cov Y q (P.L q)) (P.N q) + _ at h
    linarith
  have hLs : P.L q = P.T q.1 + P.N q := by simp [N]
  rw [proj_apply,hT,hN,hLs]
  module

private theorem L_screen (hq : q ∈ P.R) {X : V} (hX : P.proj q X = X) :
    P.g q.1 (P.L q) X = 0 := by
  rw [← hX,← jet_L]
  exact (laws hq).L_pair X

omit [CompleteSpace V] in
private theorem row_pair (X : V) {Y : V} (hY : P.proj q Y = Y) :
    P.g q.1 (P.cov P.L q (P.proj q X)) Y = (P.jet q).chi X Y := by
  change _ = P.g q.1 (P.cov P.L q (P.proj q X)) (P.proj q Y)
  rw [hY]

private theorem along_L (hq : q ∈ P.R) (X : V) :
    P.cov (fun q => P.cov P.L q (P.L q)) q X =
      -(P.D (fun q => (P.jet q).d) q X) • P.L q - (P.jet q).d • P.cov P.L q X := by
  have h : P.toLocalMetric.cov (fun q => P.cov P.L q (P.L q)) q =
      P.toLocalMetric.cov (fun q => -(P.jet q).d • P.L q) q :=
    LocalMetric.cov_congr (P := P.toLocalMetric) (fun w hw => row_L hw) hq
  change P.toLocalMetric.cov _ q X = _
  rw [h,LocalMetric.cov_smul (P := P.toLocalMetric) smooth_d.neg smooth_L hq,LocalMetric.D,
    Patch.D_neg smooth_d hq]
  change -P.D (fun q => (P.jet q).d) q X • P.L q + -(P.jet q).d • P.cov P.L q X = _
  module

/-- The screen Riccati equation `D^P_L χ = -χ² - dχ - α`. -/
theorem riccati (hq : q ∈ P.R) : P.DP₂ (fun q => (P.jet q).chi) q (P.L q) =
    -P.mul q (P.jet q).chi (P.jet q).chi - (P.jet q).d • (P.jet q).chi - P.alpha q := by
  have hL := laws hq
  ext X₀ Y₀
  set X := P.proj q X₀ with hXd
  set Y := P.proj q Y₀ with hYd
  have hX : P.proj q X = X := proj_proj hq X₀
  have hY : P.proj q Y = Y := proj_proj hq Y₀
  have sX : P.Smooth (fun w => P.proj w X) := smooth_proj.at X
  have sY : P.Smooth (fun w => P.proj w Y) := smooth_proj.at Y
  have pX (w) (hw : w ∈ P.R) : P.proj w (P.proj w X) = P.proj w X := proj_proj hw X
  have pY (w) (hw : w ∈ P.R) : P.proj w (P.proj w Y) = P.proj w Y := proj_proj hw Y
  have hc := P.toLocalMetric.smooth_cov smooth_L
  set V₁ := P.cov (fun w => P.proj w X) q (P.L q)
  set V₂ := P.cov (fun w => P.proj w Y) q (P.L q)
  have h₁ : V₁ = P.proj q V₁ - (P.jet q).U X • P.L q := by
    have h := cov_screen sX pX hq
    rwa [hX] at h
  have h₂ : V₂ = P.proj q V₂ - (P.jet q).U Y • P.L q := by
    have h := cov_screen sY pY hq
    rwa [hY] at h
  -- evaluation of the form on the projected fields
  have he := eval_two smooth_chi sX sY hq (P.L q)
  have hr : P.D (fun w => (P.jet w).chi (P.proj w X) (P.proj w Y)) q (P.L q) =
      P.D (fun w => P.g w.1 (P.cov P.L w (P.proj w X)) (P.proj w Y)) q (P.L q) :=
    congrArg (fun B : V →L[ℝ] ℝ => B (P.L q)) (Patch.D_congr (fun w hw => by
      have h := row_pair (P.proj w X) (pY w hw)
      rw [pX w hw] at h
      exact h.symm) hq)
  have hm := LocalMetric.compatible (P := P.toLocalMetric) (hc.apply sX) sY hq (P.L q)
  rw [hr] at he
  change P.D (fun w => P.g w.1 (P.cov P.L w (P.proj w X)) (P.proj w Y)) q (P.L q) = _ at hm
  rw [he] at hm
  simp only [hX,hY] at hm
  -- the Ricci identity
  have hi := LocalMetric.ricci_identity (P := P.toLocalMetric) smooth_L smooth_L sX hq
  rw [show P.toLocalMetric.cov (fun q => P.toLocalMetric.cov P.L q (P.L q)) q = _ from
    ContinuousLinearMap.ext fun Z => rfl] at hi
  have hi' : P.cov (fun w => P.cov P.L w (P.proj w X)) q (P.L q) =
      P.Rop q.1 (P.L q) X (P.L q) + (-(P.D (fun q => (P.jet q).d) q X) • P.L q -
        (P.jet q).d • P.cov P.L q X) + (P.cov P.L q V₁ - P.cov P.L q (P.cov P.L q X)) := by
    have h := hi
    simp only [hX] at h
    rw [← along_L hq X,← map_sub,← h]
    change _ = _ - P.cov (fun q => P.cov P.L q (P.L q)) q X - P.cov P.L q (V₁ - _) + _ + _
    abel
  have hLY : P.g q.1 (P.L q) Y = 0 := L_screen hq hY
  have hAX : P.g q.1 (P.cov P.L q X) Y = (P.jet q).chi X Y := by
    have h := row_pair X hY
    rwa [hX] at h
  have hLL : P.g q.1 (P.cov P.L q (P.L q)) Y = 0 := by
    rw [row_L hq,map_smul,smul_apply,hLY,smul_zero]
  have hV₁ : P.g q.1 (P.cov P.L q V₁) Y = (P.jet q).chi V₁ Y := by
    rw [h₁,map_sub,map_smul,map_sub,map_smul,sub_apply,smul_apply,hLL,smul_zero,sub_zero,
      row_pair V₁ hY,map_sub,map_smul,sub_apply,smul_apply]
    have h0 : (P.jet q).chi (P.L q) Y = 0 := by
      rw [← show (P.jet q).chi (P.proj q (P.L q)) Y = _ from hL.chi_proj_left _ _,proj_L hq,
        map_zero,zero_apply]
    rw [h0,smul_zero,sub_zero]
    exact (hL.chi_proj_left _ _).symm
  have hV₂ : P.g q.1 (P.cov P.L q X) V₂ = (P.jet q).chi X V₂ := by
    have h0 : P.g q.1 (P.cov P.L q X) (P.L q) = 0 := by
      have h := hL.DL_L X
      rwa [jet_L] at h
    have h3 : P.g q.1 (P.cov P.L q X) (P.proj q V₂) = (P.jet q).chi X V₂ := by
      have h := row_pair X (proj_proj hq V₂)
      rw [hX,show (P.jet q).chi X (P.proj q V₂) = _ from hL.chi_proj_right _ _] at h
      exact h
    rw [← h3]
    conv_lhs => rw [h₂]
    rw [map_sub,map_smul,h0,smul_zero,sub_zero]
  have hAA : P.g q.1 (P.cov P.L q (P.cov P.L q X)) Y = P.mul q (P.jet q).chi (P.jet q).chi X Y := by
    have h := row_proj hq X
    rw [hX] at h
    have hs : P.proj q (P.sharp q ((P.jet q).chi X)) = P.sharp q ((P.jet q).chi X) :=
      hL.sharp_proj (a := (P.jet q).chi X) fun Z => hL.chi_proj_right X Z
    have h3 := row_pair (P.sharp q ((P.jet q).chi X)) hY
    rw [hs] at h3
    rw [h,map_sub,map_smul,map_sub,map_smul,sub_apply,smul_apply,hLL,smul_zero,sub_zero,h3]
    rfl
  have hR : P.g q.1 (P.Rop q.1 (P.L q) X (P.L q)) Y = -P.alpha q X Y := by
    have h := LocalMetric.four_swap_last (P := P.toLocalMetric) hq.1 (P.L q) X Y (P.L q)
    rw [alpha_apply,hX,hY]
    exact h
  have hD : P.DP₂ (fun q => (P.jet q).chi) q (P.L q) X₀ Y₀ =
      P.toLocalMetric.covT (fun q => two (P.jet q).chi) q (P.L q) ![X,Y] := by
    rw [DP₂,untwo_apply,DP_eq screen_chi hq,pull_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hg : P.g q.1 (P.cov (fun w => P.cov P.L w (P.proj w X)) q (P.L q)) Y =
      -P.alpha q X Y - (P.jet q).d * (P.jet q).chi X Y + (P.jet q).chi V₁ Y -
        P.mul q (P.jet q).chi (P.jet q).chi X Y := by
    rw [hi']
    simp only [map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul]
    rw [hR,hLY,hAX,hV₁,hAA]
    ring
  have hfin : P.toLocalMetric.covT (fun q => two (P.jet q).chi) q (P.L q) ![X,Y] =
      -P.mul q (P.jet q).chi (P.jet q).chi X Y - (P.jet q).d * (P.jet q).chi X Y -
        P.alpha q X Y := by
    have h : P.toLocalMetric.covT (fun q => two (P.jet q).chi) q (P.L q) ![X,Y] +
        (P.jet q).chi V₁ Y + (P.jet q).chi X V₂ =
          P.g q.1 (P.cov (fun w => P.cov P.L w (P.proj w X)) q (P.L q)) Y +
            P.g q.1 (P.cov P.L q X) V₂ := hm
    rw [hg,hV₂] at h
    linarith
  have hp : P.mul q (P.jet q).chi (P.jet q).chi X Y = P.mul q (P.jet q).chi (P.jet q).chi X₀ Y₀ :=
    (screen_mul (P := P) screen_chi screen_chi).proj_two hq X₀ Y₀
  have hq' : (P.jet q).chi X Y = (P.jet q).chi X₀ Y₀ :=
    (hL.chi_proj_left _ _).trans (hL.chi_proj_right _ _)
  have ha : P.alpha q X Y = P.alpha q X₀ Y₀ := by
    rw [alpha_apply,alpha_apply,hX,hY]
  rw [hD,hfin,hp,hq',ha]
  rfl

/-- The curvature `β` as an outgoing component with the unit normal. -/
theorem beta_normal (hq : q ∈ P.R) (X : V) :
    P.four q.1 (P.L q) (P.N q) (P.proj q X) (P.L q) = P.beta q X := by
  have hB : P.B q = P.L q - P.N q - P.N q := by simp only [B,N]; abel
  have h0 : P.four q.1 (P.proj q X) (P.L q) (P.L q) (P.L q) = 0 := by
    have h := LocalMetric.four_swap_last (P := P.toLocalMetric) hq.1 (P.proj q X) (P.L q) (P.L q)
      (P.L q)
    change P.four q.1 _ _ _ _ = -P.four q.1 _ _ _ _ at h
    linarith
  rw [beta_apply,hB,LocalMetric.four_sub,LocalMetric.four_sub,h0,
    LocalMetric.four_pair hq.1 (P.L q),
    LocalMetric.four_swap_last hq.1 (P.proj q X) (P.L q) (P.L q) (P.N q)]
  ring

/-- The outgoing torsion equation `D^P_L ζ = -χ(U+ζ) - β`. -/
theorem torsion (hq : q ∈ P.R) : P.DP₁ (fun q => (P.jet q).zeta) q (P.L q) =
    -P.mulV q (P.jet q).chi ((P.jet q).U + (P.jet q).zeta) - P.beta q := by
  have hL := laws hq
  ext X₀
  set X := P.proj q X₀ with hXd
  have hX : P.proj q X = X := proj_proj hq X₀
  have sX : P.Smooth (fun w => P.proj w X) := smooth_proj.at X
  have pX (w) (hw : w ∈ P.R) : P.proj w (P.proj w X) = P.proj w X := proj_proj hw X
  have hc := P.toLocalMetric.smooth_cov smooth_L
  set V₁ := P.cov (fun w => P.proj w X) q (P.L q)
  have h₁ : V₁ = P.proj q V₁ - (P.jet q).U X • P.L q := by
    have h := cov_screen sX pX hq
    rwa [hX] at h
  have hLX : P.g q.1 (P.L q) X = 0 := L_screen hq hX
  have hz (Z : V) : P.g q.1 (P.sharp q (P.jet q).zeta) Z = (P.jet q).zeta Z := hL.sharp_pair _ Z
  have hN (w) (hw : w ∈ P.R) (Y : V) (hY : P.proj w Y = Y) :
      P.g w.1 (P.cov P.L w (P.N w)) Y = -(P.jet w).zeta Y := by
    have hz : P.g w.1 (P.sharp w (P.jet w).zeta) Y = (P.jet w).zeta Y := (laws hw).sharp_pair _ Y
    rw [row_N hw,map_sub,map_smul,sub_apply,smul_apply,L_screen hw hY,hz,smul_zero,zero_sub]
  have he := eval_one smooth_zeta sX hq (P.L q)
  have hr : P.D (fun w => (P.jet w).zeta (P.proj w X)) q (P.L q) =
      -P.D (fun w => P.g w.1 (P.cov P.L w (P.N w)) (P.proj w X)) q (P.L q) := by
    have h := Patch.D_neg (P.toLocalMetric.smooth_metric.apply₂ (hc.apply smooth_N) sX) hq
    rw [← neg_apply]
    refine congrArg (fun B : V →L[ℝ] ℝ => B (P.L q)) (Eq.trans ?_ h)
    exact Patch.D_congr (fun w hw => by
      change _ = -P.g w.1 (P.cov P.L w (P.N w)) (P.proj w X)
      rw [hN w hw _ (pX w hw),neg_neg]) hq
  have hm := LocalMetric.compatible (P := P.toLocalMetric) (hc.apply smooth_N) sX hq (P.L q)
  change P.D (fun w => P.g w.1 (P.cov P.L w (P.N w)) (P.proj w X)) q (P.L q) =
    P.g q.1 (P.cov (fun w => P.cov P.L w (P.N w)) q (P.L q)) (P.proj q X) +
      P.g q.1 (P.cov P.L q (P.N q)) V₁ at hm
  rw [hr,hm] at he
  have hV₁ : P.g q.1 (P.cov P.L q (P.N q)) V₁ = -(P.jet q).zeta V₁ := by
    have h0 : P.g q.1 (P.cov P.L q (P.N q)) (P.L q) = 0 := by
      have h := hL.DL_L (P.N q)
      rwa [jet_L] at h
    conv_lhs => rw [h₁]
    rw [map_sub,map_smul,h0,smul_zero,sub_zero,hN q hq _ (proj_proj hq V₁)]
    exact congrArg Neg.neg (hL.zeta_proj V₁)
  -- the Ricci identity
  have hi := LocalMetric.ricci_identity (P := P.toLocalMetric) smooth_L smooth_L smooth_N hq
  have hi' : P.cov (fun w => P.cov P.L w (P.N w)) q (P.L q) =
      P.Rop q.1 (P.L q) (P.N q) (P.L q) + (-(P.D (fun q => (P.jet q).d) q (P.N q)) • P.L q -
        (P.jet q).d • P.cov P.L q (P.N q)) + (P.cov P.L q (P.cov P.N q (P.L q)) -
          P.cov P.L q (P.cov P.L q (P.N q))) := by
    rw [← along_L hq (P.N q),← map_sub,← hi]
    change _ = P.cov (fun w => P.cov P.L w (P.N w)) q (P.L q) -
      P.cov (fun q => P.cov P.L q (P.L q)) q (P.N q) - P.cov P.L q _ + _ + _
    abel
  have hsh (b : V →L[ℝ] ℝ) (hb : ∀ X, b (P.proj q X) = b X) :
      P.g q.1 (P.cov P.L q (P.sharp q b)) X = P.mulV q (P.jet q).chi b X := by
    have hp : P.proj q (P.sharp q b) = P.sharp q b := hL.sharp_proj hb
    have h := row_pair (P.sharp q b) hX
    rw [hp] at h
    exact h.trans (hL.chi_symm _ _)
  have hU := hsh (P.jet q).U hL.U_proj
  have hZ := hsh (P.jet q).zeta hL.zeta_proj
  have hLL : P.g q.1 (P.cov P.L q (P.L q)) X = 0 := by
    rw [row_L hq,map_smul,smul_apply,hLX,smul_zero]
  have hT : P.g q.1 (P.cov P.L q (P.T q.1)) X = (P.jet q).zeta X := by
    rw [row_T hq,map_add,map_smul,add_apply,smul_apply,hLX,hz,smul_zero,zero_add]
  have hNN : P.g q.1 (P.cov P.L q (P.cov P.L q (P.N q))) X =
      -P.mulV q (P.jet q).chi (P.jet q).zeta X := by
    rw [row_N hq,map_sub,map_smul,map_sub,map_smul,sub_apply,smul_apply,hLL,hZ,smul_zero,zero_sub]
  have hLN : P.g q.1 (P.cov P.L q (P.cov P.N q (P.L q))) X =
      P.mulV q (P.jet q).chi (P.jet q).U X - (P.jet q).d * (P.jet q).zeta X := by
    rw [row_normal hq,map_sub,map_smul,map_sub,map_smul,sub_apply,smul_apply,hU,hT,smul_eq_mul]
  have hR : P.g q.1 (P.Rop q.1 (P.L q) (P.N q) (P.L q)) X = P.beta q X := by
    have h := beta_normal hq X
    rwa [hX] at h
  have hg : P.g q.1 (P.cov (fun w => P.cov P.L w (P.N w)) q (P.L q)) X =
      P.beta q X + P.mulV q (P.jet q).chi (P.jet q).U X +
        P.mulV q (P.jet q).chi (P.jet q).zeta X := by
    rw [hi']
    simp only [map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul]
    rw [hR,hLX,hN q hq X hX,hLN,hNN]
    ring
  have hD : P.DP₁ (fun q => (P.jet q).zeta) q (P.L q) X₀ =
      P.toLocalMetric.covT (fun q => one (P.jet q).zeta) q (P.L q) ![X] := by
    rw [DP₁,unone_apply,DP_eq screen_zeta hq,pull_apply]
    congr 1
    funext i
    fin_cases i
    rfl
  rw [hX,hg,hV₁] at he
  have hfin : P.toLocalMetric.covT (fun q => one (P.jet q).zeta) q (P.L q) ![X] =
      -(P.beta q X + P.mulV q (P.jet q).chi (P.jet q).U X +
        P.mulV q (P.jet q).chi (P.jet q).zeta X) := by
    linarith
  have hmV (b : V →L[ℝ] ℝ) : P.mulV q (P.jet q).chi b X = P.mulV q (P.jet q).chi b X₀ := by
    rw [mulV_apply,mulV_apply]
    exact hL.chi_proj_left _ _
  have hβ : P.beta q X = P.beta q X₀ := by rw [beta_apply,beta_apply,hX]
  have hs : P.mulV q (P.jet q).chi ((P.jet q).U + (P.jet q).zeta) X₀ =
      P.mulV q (P.jet q).chi (P.jet q).U X₀ + P.mulV q (P.jet q).chi (P.jet q).zeta X₀ := by
    simp only [mulV_apply,sharp,map_add]
  rw [hD,hfin,hmV,hmV,hβ]
  change _ = -P.mulV q (P.jet q).chi ((P.jet q).U + (P.jet q).zeta) X₀ - P.beta q X₀
  rw [hs]
  ring

end Curvature.Optical.AngularGeometry.LocalOptics
