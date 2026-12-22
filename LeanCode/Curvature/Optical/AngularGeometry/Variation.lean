import Curvature.Optical.AngularGeometry.Screen

/-!
# Projected angular derivatives of forms

Parts (c)–(f) of `st:first-angular:algebra` in a chart, for screen covectors and screen
bilinear forms in their projected extensions. Raising an index and multiplying with the
inverse metric do not involve the angle. A normal slot created by the projection
vanishes in every contraction with a screen tensor.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.LocalOptics

open Chart (Form Lin)

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (P : LocalOptics V Θ) {q : V × Θ} (ϑ : Θ)

/-- The projected angular derivative of a covector field. -/
def dang₁ (a : V × Θ → V →L[ℝ] ℝ) (q : V × Θ) : V →L[ℝ] ℝ :=
  unone (P.dang ϑ (fun q => one (a q)) q)

/-- The projected angular derivative of a field of bilinear forms. -/
def dang₂ (A : V × Θ → Form V) (q : V × Θ) : Form V := untwo (P.dang ϑ (fun q => two (A q)) q)

/-- The projected covariant derivative of a covector field. -/
def DP₁ (a : V × Θ → V →L[ℝ] ℝ) (q : V × Θ) (X : V) : V →L[ℝ] ℝ :=
  unone (P.DP (fun q => one (a q)) q X)

/-- The projected covariant derivative of a field of bilinear forms. -/
def DP₂ (A : V × Θ → Form V) (q : V × Θ) (X : V) : Form V :=
  untwo (P.DP (fun q => two (A q)) q X)

/-- The section differential `∇̸f = d_P f`. -/
def gradP (f : V × Θ → ℝ) (q : V × Θ) : V →L[ℝ] ℝ := (P.D f q).comp (P.proj q)

/-- The product `(AC)_{XY} = ∑_D A_{XD}C_{DY}`, contracted with the inverse metric. -/
def mul (q : V × Θ) (A C : Form V) : Form V := C.comp ((P.g q.1).inverse.comp A)

/-- The product `(Aa)_X = ∑_D A_{XD}a_D`. -/
def mulV (q : V × Θ) (A : Form V) (a : V →L[ℝ] ℝ) : V →L[ℝ] ℝ := A.flip (P.sharp q a)

variable {P} {a c : V × Θ → V →L[ℝ] ℝ} {A C : V × Θ → Form V}

theorem mul_apply (q : V × Θ) (A C : Form V) (X Y : V) :
    P.mul q A C X Y = C (P.sharp q (A X)) Y := rfl

theorem mulV_apply (q : V × Θ) (A : Form V) (a : V →L[ℝ] ℝ) (X : V) :
    P.mulV q A a X = A X (P.sharp q a) := rfl

theorem screen_one (ha : P.Smooth a) (h : ∀ q ∈ P.R, ∀ X, a q (P.proj q X) = a q X) :
    P.Screen (fun q => one (a q)) where
  smooth := Patch.Smooth.clm one ha
  bar_eq q hq := ContinuousMultilinearMap.ext fun m => h q hq (m 0)

theorem screen_two (hA : P.Smooth A) (h : ∀ q ∈ P.R, ∀ X Y, A q (P.proj q X) Y = A q X Y)
    (h' : ∀ q ∈ P.R, ∀ X Y, A q X (P.proj q Y) = A q X Y) :
    P.Screen (fun q => two (A q)) where
  smooth := Patch.Smooth.clm two hA
  bar_eq q hq := ContinuousMultilinearMap.ext fun m => by
    change A q (P.proj q (m 0)) (P.proj q (m 1)) = A q (m 0) (m 1)
    rw [h q hq,h' q hq]

theorem Screen.smooth_one (ha : P.Screen (fun q => one (a q))) : P.Smooth a :=
  (Patch.Smooth.clm unone ha.smooth).congr fun q _ => (unone_one (a q)).symm

theorem Screen.smooth_two (hA : P.Screen (fun q => two (A q))) : P.Smooth A :=
  (Patch.Smooth.clm untwo hA.smooth).congr fun q _ => (untwo_two (A q)).symm

theorem Screen.proj_one (ha : P.Screen (fun q => one (a q))) (hq : q ∈ P.R) (X : V) :
    a q (P.proj q X) = a q X :=
  DFunLike.congr_fun (ha.bar_eq q hq) ![X]

theorem Screen.proj_two (hA : P.Screen (fun q => two (A q))) (hq : q ∈ P.R) (X Y : V) :
    A q (P.proj q X) (P.proj q Y) = A q X Y :=
  DFunLike.congr_fun (hA.bar_eq q hq) ![X,Y]

theorem dang₁_apply (ha : P.Screen (fun q => one (a q))) (hq : q ∈ P.R) (X : V) :
    P.dang₁ ϑ a q X = dot ϑ a q (P.proj q X) := by
  rw [dang₁,unone_apply,dang_eq ϑ ha hq,Patch.dot_map ϑ one ha.smooth_one hq]
  rfl

theorem dang₂_apply (hA : P.Screen (fun q => two (A q))) (hq : q ∈ P.R) (X Y : V) :
    P.dang₂ ϑ A q X Y = dot ϑ A q (P.proj q X) (P.proj q Y) := by
  rw [dang₂,untwo_apply,dang_eq ϑ hA hq,Patch.dot_map ϑ two hA.smooth_two hq]
  rfl

variable [CompleteSpace V]

theorem Screen.left (hA : P.Screen (fun q => two (A q))) (hq : q ∈ P.R) (X Y : V) :
    A q (P.proj q X) Y = A q X Y := by
  rw [← hA.proj_two hq,proj_proj hq,hA.proj_two hq]

theorem Screen.right (hA : P.Screen (fun q => two (A q))) (hq : q ∈ P.R) (X Y : V) :
    A q X (P.proj q Y) = A q X Y := by
  rw [← hA.proj_two hq,proj_proj hq,hA.proj_two hq]

theorem Screen.dang_one (ha : P.Screen (fun q => one (a q))) :
    P.Screen (fun q => one (P.dang₁ ϑ a q)) := by
  simpa only [dang₁,one_unone] using ha.dang ϑ

theorem Screen.dang_two (hA : P.Screen (fun q => two (A q))) :
    P.Screen (fun q => two (P.dang₂ ϑ A q)) := by
  simpa only [dang₂,two_untwo] using hA.dang ϑ

/-! ### The coefficient fields are screen tensors -/

theorem screen_kappa : P.Screen (fun q => one (P.jet q).kappa) :=
  screen_one smooth_kappa fun _ hq => (laws hq).kappa_proj

theorem screen_v : P.Screen (fun q => one (P.jet q).v) :=
  screen_one smooth_v fun _ hq => (laws hq).v_proj

theorem screen_zeta : P.Screen (fun q => one (P.jet q).zeta) :=
  screen_one smooth_zeta fun _ hq => (laws hq).zeta_proj

theorem screen_U : P.Screen (fun q => one (P.jet q).U) :=
  screen_one smooth_U fun _ hq => (laws hq).U_proj

theorem screen_chi : P.Screen (fun q => two (P.jet q).chi) :=
  screen_two smooth_chi (fun _ hq => (laws hq).chi_proj_left) fun _ hq => (laws hq).chi_proj_right

theorem screen_eta : P.Screen (fun q => two (P.jet q).eta) :=
  screen_two smooth_eta (fun _ hq => (laws hq).eta_proj_left) fun _ hq => (laws hq).eta_proj_right

/-! ### Part (c) -/

private theorem N_proj (hq : q ∈ P.R) (X : V) : P.g q.1 (P.N q) (P.proj q X) = 0 :=
  (laws hq).N_pair X

private theorem W_proj (hq : q ∈ P.R) (X : V) :
    P.g q.1 (P.W ϑ q) (P.proj q X) = P.g q.1 (P.W ϑ q) X := by
  rw [show P.g q.1 (P.W ϑ q) (P.proj q X) = P.g q.1 (P.proj q (P.W ϑ q)) X from
    ((laws hq).proj_symm _ X).symm,proj_W ϑ hq]

theorem dang_kappa (hq : q ∈ P.R) : P.dang₁ ϑ (fun q => (P.jet q).kappa) q =
    (P.jet q).eta (P.W ϑ q) - (P.jet q).delta • P.g q.1 (P.W ϑ q) := by
  ext X
  rw [dang₁_apply ϑ screen_kappa hq,dot_kappa ϑ hq,N_proj hq,W_proj ϑ hq,
    show (P.jet q).eta (P.W ϑ q) (P.proj q X) = _ from (laws hq).eta_proj_right _ X,
    mul_zero,sub_zero]
  rfl

theorem dang_v (hq : q ∈ P.R) : P.dang₁ ϑ (fun q => (P.jet q).v) q =
    -((P.jet q).qn • P.g q.1 (P.W ϑ q)) := by
  ext X
  rw [dang₁_apply ϑ screen_v hq,dot_v ϑ hq,N_proj hq,W_proj ϑ hq,mul_zero,sub_zero]
  rfl

theorem dang_U (hq : q ∈ P.R) : P.dang₁ ϑ (fun q => (P.jet q).U) q =
    (P.jet q).eta (P.W ϑ q) - (P.jet q).d • P.g q.1 (P.W ϑ q) := by
  ext X
  have hk := DFunLike.congr_fun (dang_kappa ϑ hq) X
  have hv := DFunLike.congr_fun (dang_v ϑ hq) X
  rw [dang₁_apply ϑ screen_kappa hq] at hk
  rw [dang₁_apply ϑ screen_v hq] at hv
  have hs : dot ϑ (fun q => (P.jet q).U) q = _ := Patch.dot_sub ϑ smooth_kappa smooth_v hq
  rw [dang₁_apply ϑ screen_U hq,hs,sub_apply,hk,hv]
  simp only [sub_apply,neg_apply,smul_apply,smul_eq_mul,Jet.d]
  ring

/-! ### Part (d) -/

theorem screen_gradP {f : V × Θ → ℝ} (hf : P.Smooth f) :
    P.Screen (fun q => one (P.gradP f q)) :=
  screen_one (hf.D.comp smooth_proj) fun q hq X => congrArg (P.D f q) (proj_proj hq X)

theorem dang_gradP {f : V × Θ → ℝ} (hf : P.Smooth f) (hq : q ∈ P.R) :
    P.dang₁ ϑ (P.gradP f) q = P.gradP (dot ϑ f) q - P.D f q (P.N q) • P.g q.1 (P.W ϑ q) := by
  ext X
  rw [dang₁_apply ϑ (screen_gradP hf) hq,
    ← Patch.dot_at ϑ (screen_gradP hf).smooth_one hq]
  have h := Patch.dot_apply ϑ hf.D (smooth_proj.at (P.proj q X)) hq
  rw [Patch.dot_at ϑ smooth_proj hq,dot_proj_screen ϑ hq,proj_proj hq,hf.dot_D ϑ hq] at h
  refine h.trans ?_
  rw [map_smul,P.symm _ hq.1 X]
  change P.D (dot ϑ f) q (P.proj q X) + -P.g q.1 (P.W ϑ q) X * P.D f q (P.N q) =
    P.D (dot ϑ f) q (P.proj q X) - P.D f q (P.N q) * P.g q.1 (P.W ϑ q) X
  ring

/-! ### Part (e) -/

/-- The derivative of a raised screen covector. -/
theorem dot_sharp (ha : P.Screen (fun q => one (a q))) (hq : q ∈ P.R) :
    dot ϑ (fun q => P.sharp q (a q)) q =
      P.sharp q (P.dang₁ ϑ a q) - a q (P.W ϑ q) • P.N q := by
  have hL := laws hq
  have h : dot ϑ (fun q => P.sharp q (a q)) q = P.sharp q (dot ϑ a q) :=
    Patch.dot_fiber ϑ (fun z => (P.g z).inverse) ha.smooth_one hq
  rw [h]
  refine hL.ext fun X => ?_
  have hs := dot_split ϑ ha hq ![X]
  rw [Patch.dot_map ϑ one ha.smooth_one hq] at hs
  simp only [Fin.sum_univ_one,one_apply] at hs
  change dot ϑ a q X = P.dang ϑ (fun q => one (a q)) q ![X] - P.g q.1 X (P.N q) * a q (P.W ϑ q)
    at hs
  have hd : P.dang ϑ (fun q => one (a q)) q ![X] = P.dang₁ ϑ a q X := (unone_apply _ X).symm
  have h1 : P.g q.1 (P.sharp q (dot ϑ a q)) X = dot ϑ a q X := hL.sharp_pair _ X
  have h2 : P.g q.1 (P.sharp q (P.dang₁ ϑ a q)) X = P.dang₁ ϑ a q X := hL.sharp_pair _ X
  change P.g q.1 _ X = P.g q.1 _ X
  rw [h1,map_sub,map_smul,sub_apply,smul_apply,h2,hs,hd,smul_eq_mul,P.symm _ hq.1 X]
  ring

/-- The full angular derivative of a symmetric screen form. -/
theorem dot_symmetric (hA : P.Screen (fun q => two (A q))) (hq : q ∈ P.R)
    (hs : ∀ X Y, A q X Y = A q Y X) (X Y : V) :
    dot ϑ A q X Y = P.dang₂ ϑ A q X Y - P.g q.1 (P.N q) X * A q (P.W ϑ q) Y -
      A q (P.W ϑ q) X * P.g q.1 (P.N q) Y := by
  have h := dot_split ϑ hA hq ![X,Y]
  rw [Patch.dot_map ϑ two hA.smooth_two hq] at h
  simp only [Fin.sum_univ_two,two_apply] at h
  change dot ϑ A q X Y = P.dang ϑ (fun q => two (A q)) q ![X,Y] -
    (P.g q.1 X (P.N q) * A q (P.W ϑ q) Y + P.g q.1 Y (P.N q) * A q X (P.W ϑ q)) at h
  rw [h,hs X,P.symm _ hq.1 X,P.symm _ hq.1 Y,dang₂,untwo_apply]
  ring

/-! ### Products in part (f) -/

theorem screen_mul (hA : P.Screen (fun q => two (A q))) (hC : P.Screen (fun q => two (C q))) :
    P.Screen (fun q => two (P.mul q (A q) (C q))) := by
  refine screen_two (hC.smooth_two.comp ((Patch.Smooth.lift P.toLocalMetric.smooth_inverse).comp
    hA.smooth_two)) (fun q hq X Y => ?_) fun q hq X Y => ?_
  · rw [mul_apply,mul_apply,show A q (P.proj q X) = A q X from
      ContinuousLinearMap.ext fun Y => hA.left hq X Y]
  · rw [mul_apply,mul_apply,hC.right hq]

theorem screen_mulV (hA : P.Screen (fun q => two (A q))) (ha : P.Screen (fun q => one (a q))) :
    P.Screen (fun q => one (P.mulV q (A q) (a q))) := by
  refine screen_one (hA.smooth_two.flip.apply
    ((Patch.Smooth.lift P.toLocalMetric.smooth_inverse).apply ha.smooth_one)) fun q hq X => ?_
  rw [mulV_apply,mulV_apply,hA.left hq]

/-- The product rule for a contraction of two screen forms. -/
theorem dang_mul (hA : P.Screen (fun q => two (A q))) (hC : P.Screen (fun q => two (C q)))
    (hq : q ∈ P.R) : P.dang₂ ϑ (fun q => P.mul q (A q) (C q)) q =
      P.mul q (P.dang₂ ϑ A q) (C q) + P.mul q (A q) (P.dang₂ ϑ C q) := by
  have hL := laws hq
  ext X Y
  have hX := hA.smooth_two.at (P.proj q X)
  have hY : P.proj q (P.proj q Y) = P.proj q Y := proj_proj hq Y
  have hr : dot ϑ (fun q' => P.sharp q' (A q' (P.proj q X))) q =
      P.sharp q (dot ϑ A q (P.proj q X)) := by
    rw [← Patch.dot_at ϑ hA.smooth_two hq]
    exact Patch.dot_fiber ϑ (fun z => (P.g z).inverse) hX hq
  have h := Patch.dot_apply₂ ϑ hC.smooth_two
    ((Patch.Smooth.lift P.toLocalMetric.smooth_inverse).apply hX) (.const (P.proj q Y)) hq
  rw [Patch.dot_const,map_zero,add_zero] at h
  change dot ϑ (fun q' => P.mul q' (A q') (C q') (P.proj q X) (P.proj q Y)) q =
    dot ϑ C q (P.sharp q (A q (P.proj q X))) (P.proj q Y) +
      C q (dot ϑ (fun q' => P.sharp q' (A q' (P.proj q X))) q) (P.proj q Y) at h
  have hm := (screen_mul hA hC).smooth_two
  have hs1 : P.proj q (P.sharp q (A q X)) = P.sharp q (A q X) :=
    hL.sharp_proj (a := A q X) fun Z => hA.right hq X Z
  have hs2 : P.proj q (P.sharp q (dot ϑ A q (P.proj q X))) = P.sharp q (P.dang₂ ϑ A q X) := by
    refine (hL.proj_sharp _).trans (congrArg (P.sharp q) (ContinuousLinearMap.ext fun Z => ?_))
    exact (dang₂_apply ϑ hA hq X Z).symm
  rw [dang₂_apply ϑ (screen_mul hA hC) hq,← Patch.dot_at ϑ hm hq,
    ← Patch.dot_at ϑ (hm.at _) hq,h,hr]
  rw [show A q (P.proj q X) = A q X from ContinuousLinearMap.ext fun Z => hA.left hq X Z,
    ← hC.left hq (P.sharp q (dot ϑ A q (P.proj q X))),hs2,hC.right hq,add_apply,add_apply,
    mul_apply,mul_apply,dang₂_apply ϑ hC hq,hs1]
  ring

/-- The product rule for a screen form applied to a screen covector. -/
theorem dang_mulV (hA : P.Screen (fun q => two (A q))) (ha : P.Screen (fun q => one (a q)))
    (hq : q ∈ P.R) : P.dang₁ ϑ (fun q => P.mulV q (A q) (a q)) q =
      P.mulV q (P.dang₂ ϑ A q) (a q) + P.mulV q (A q) (P.dang₁ ϑ a q) := by
  have hL := laws hq
  ext X
  have hsm := (Patch.Smooth.lift P.toLocalMetric.smooth_inverse).apply ha.smooth_one
  have h := Patch.dot_apply₂ ϑ hA.smooth_two (.const (P.proj q X)) hsm hq
  rw [Patch.dot_const,map_zero,zero_apply,add_zero] at h
  change dot ϑ (fun q' => P.mulV q' (A q') (a q') (P.proj q X)) q =
    dot ϑ A q (P.proj q X) (P.sharp q (a q)) +
      A q (P.proj q X) (dot ϑ (fun q' => P.sharp q' (a q')) q) at h
  have hs : P.proj q (P.sharp q (a q)) = P.sharp q (a q) :=
    hL.sharp_proj (a := a q) fun Z => ha.proj_one hq Z
  rw [dang₁_apply ϑ (screen_mulV hA ha) hq,← Patch.dot_at ϑ (screen_mulV hA ha).smooth_one hq,h,
    dot_sharp ϑ ha hq,map_sub,map_smul,← hA.right hq _ (P.N q),proj_N hq,map_zero,smul_zero,
    sub_zero,hA.left hq,add_apply,mulV_apply,mulV_apply,dang₂_apply ϑ hA hq,hs]

end Curvature.Optical.AngularGeometry.LocalOptics
