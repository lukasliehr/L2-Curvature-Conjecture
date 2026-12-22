import Curvature.Optical.AngularGeometry.Local

/-!
# Angular derivatives of the frame and of the coefficients

Parts (a)–(c) of `st:first-angular:algebra` in a chart. The time normal and its second
form do not depend on the angle. Differentiating the unit relations of `N` puts `W`
into the screen, and the coefficients follow from the varying factors `N` and `Π`.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.LocalOptics

open Chart (Form Lin)

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (P : LocalOptics V Θ) {q : V × Θ} (ϑ : Θ)

/-- The projection onto the screen. -/
def proj (q : V × Θ) : V →L[ℝ] V := (P.jet q).proj
/-- The incoming null vector. -/
def B (q : V × Θ) : V := P.T q.1 - P.N q
/-- The angular derivative `W = d_ω N`. -/
def W (q : V × Θ) : V := dot ϑ P.N q
/-- The angular derivative `q = d_ω b`. -/
def bdot (q : V × Θ) : ℝ := dot ϑ P.b q

variable {P}

theorem proj_apply (q : V × Θ) (X : V) :
    P.proj q X = X + P.g q.1 X (P.T q.1) • P.T q.1 - P.g q.1 X (P.N q) • P.N q := rfl

theorem jet_B (q : V × Θ) : (P.jet q).B = P.B q := rfl

/-- The second form and the lapse gradient do not depend on the angle. -/
theorem jet_k (q : V × Θ) : (P.jet q).k = (P.jet (q.1,0)).k := rfl
theorem jet_dn (q : V × Θ) : (P.jet q).dn = (P.jet (q.1,0)).dn := rfl

theorem dot_T : dot ϑ P.Tq q = 0 := Patch.dot_lift ϑ P.T q

theorem dot_k : dot ϑ (fun q => (P.jet q).k) q = 0 :=
  Patch.dot_lift ϑ (fun z => (P.jet (z,0)).k) q

theorem dot_dn : dot ϑ (fun q => (P.jet q).dn) q = 0 :=
  Patch.dot_lift ϑ (fun z => (P.jet (z,0)).dn) q

theorem smooth_dn : P.Smooth (fun q => (P.jet q).dn) := smooth_logn.D

theorem smooth_db : P.Smooth (fun q => (P.jet q).db) := smooth_logb.D

variable [CompleteSpace V]

theorem smooth_W : P.Smooth (P.W ϑ) := smooth_N.dot ϑ

omit [CompleteSpace V] in
theorem smooth_bdot : P.Smooth (P.bdot ϑ) := smooth_b.dot ϑ

theorem smooth_DT : P.Smooth (fun q => (P.jet q).DT) := P.toLocalMetric.smooth_cov smooth_Tq

theorem smooth_DL : P.Smooth (fun q => (P.jet q).DL) := P.toLocalMetric.smooth_cov smooth_L

theorem smooth_B : P.Smooth P.B := smooth_Tq.sub smooth_N

theorem smooth_proj : P.Smooth P.proj := by
  have hg := P.toLocalMetric.smooth_metric.flip
  exact ((Patch.Smooth.const (ContinuousLinearMap.id ℝ V)).add
    ((hg.apply smooth_Tq).smulRight smooth_Tq)).sub ((hg.apply smooth_N).smulRight smooth_N)

theorem smooth_k : P.Smooth (fun q => (P.jet q).k) :=
  (P.toLocalMetric.smooth_metric.comp smooth_DT).neg

/-- The projection of a bilinear form in both slots is smooth. -/
theorem smooth_screen {A : V × Θ → Form V} (hA : P.Smooth A) :
    P.Smooth (fun q => (A q).bilinearComp (P.proj q) (P.proj q)) :=
  ((hA.comp smooth_proj).flip.comp smooth_proj).flip

theorem smooth_chi : P.Smooth (fun q => (P.jet q).chi) := by
  have hL : P.Smooth (fun q => (P.g q.1).comp ((P.jet q).DL)) :=
    P.toLocalMetric.smooth_metric.comp smooth_DL
  have he (q : V × Θ) : (P.jet q).chi =
      ((P.g q.1).comp ((P.jet q).DL)).bilinearComp (P.proj q) (P.proj q) := rfl
  simp only [he]
  exact smooth_screen hL

theorem smooth_eta : P.Smooth (fun q => (P.jet q).eta) := smooth_screen smooth_k

theorem smooth_kappa : P.Smooth (fun q => (P.jet q).kappa) := by
  have h : P.Smooth (fun q => (P.jet q).k (P.N q)) := smooth_k.apply smooth_N
  exact h.comp smooth_proj

theorem smooth_v : P.Smooth (fun q => (P.jet q).v) := smooth_dn.comp smooth_proj

theorem smooth_zeta : P.Smooth (fun q => (P.jet q).zeta) :=
  smooth_kappa.add (smooth_db.comp smooth_proj)

theorem smooth_U : P.Smooth (fun q => (P.jet q).U) := smooth_kappa.sub smooth_v

theorem smooth_delta : P.Smooth (fun q => (P.jet q).delta) := smooth_k.apply₂ smooth_N smooth_N

theorem smooth_qn : P.Smooth (fun q => (P.jet q).qn) := smooth_dn.apply smooth_N

theorem smooth_d : P.Smooth (fun q => (P.jet q).d) := smooth_delta.sub smooth_qn

theorem smooth_nu : P.Smooth (fun q => (P.jet q).nu) := smooth_delta.add smooth_qn

/-! ### Part (a) -/

theorem dot_L (hq : q ∈ P.R) : dot ϑ P.L q = P.W ϑ q := by
  have h := Patch.dot_sub ϑ smooth_L smooth_Tq hq
  rw [dot_T,sub_zero] at h
  exact h.symm

theorem dot_B (hq : q ∈ P.R) : dot ϑ P.B q = -P.W ϑ q := by
  have h := Patch.dot_sub ϑ smooth_Tq smooth_N hq
  rw [dot_T,zero_sub] at h
  exact h

theorem W_T (hq : q ∈ P.R) : P.g q.1 (P.W ϑ q) (P.T q.1) = 0 := by
  have h := LocalMetric.dot_pair (P := P.toLocalMetric) ϑ smooth_N smooth_Tq hq
  have he : dot ϑ (fun q => P.g q.1 (P.N q) (P.Tq q)) q = dot ϑ (fun _ => (0:ℝ)) q :=
    Patch.dot_congr ϑ (fun w hw => (laws hw).NT) hq
  rw [he,Patch.dot_const,dot_T,map_zero,add_zero] at h
  exact h.symm

theorem W_N (hq : q ∈ P.R) : P.g q.1 (P.W ϑ q) (P.N q) = 0 := by
  have h := LocalMetric.dot_pair (P := P.toLocalMetric) ϑ smooth_N smooth_N hq
  have he : dot ϑ (fun q => P.g q.1 (P.N q) (P.N q)) q = dot ϑ (fun _ => (1:ℝ)) q :=
    Patch.dot_congr ϑ (fun w hw => (laws hw).NN) hq
  rw [he,Patch.dot_const,P.symm _ hq.1 (P.N q)] at h
  change 0 = P.g q.1 (P.W ϑ q) (P.N q) + P.g q.1 (P.W ϑ q) (P.N q) at h
  linarith

/-- The angular derivative of the normal lies in the screen. -/
theorem proj_W (hq : q ∈ P.R) : P.proj q (P.W ϑ q) = P.W ϑ q :=
  Jet.Laws.proj_eq (W_T ϑ hq) (W_N ϑ hq)

theorem dot_proj (hq : q ∈ P.R) (X : V) : dot ϑ P.proj q X =
    -P.g q.1 X (P.W ϑ q) • P.N q - P.g q.1 X (P.N q) • P.W ϑ q := by
  rw [← Patch.dot_at ϑ smooth_proj hq]
  have hX : P.Smooth (fun _ => X) := .const X
  have hT := LocalMetric.dot_pair (P := P.toLocalMetric) ϑ hX smooth_Tq hq
  have hN := LocalMetric.dot_pair (P := P.toLocalMetric) ϑ hX smooth_N hq
  rw [Patch.dot_const,dot_T] at hT
  rw [Patch.dot_const] at hN
  have sT := P.toLocalMetric.smooth_metric.apply₂ hX smooth_Tq
  have sN := P.toLocalMetric.smooth_metric.apply₂ hX smooth_N
  have h1 := Patch.dot_smul ϑ sT smooth_Tq hq
  have h2 := Patch.dot_smul ϑ sN smooth_N hq
  have h3 := Patch.dot_sub ϑ (hX.add (sT.smul smooth_Tq)) (sN.smul smooth_N) hq
  rw [Patch.dot_add ϑ hX (sT.smul smooth_Tq) hq,h1,h2,hT,hN,Patch.dot_const,dot_T] at h3
  refine h3.trans ?_
  change _ = -P.g q.1 X (dot ϑ P.N q) • P.N q - P.g q.1 X (P.N q) • dot ϑ P.N q
  simp only [map_zero,zero_apply,add_zero,zero_add,zero_smul,smul_zero]
  module

/-- On a horizontal vector only the normal term remains. -/
theorem dot_proj_screen (hq : q ∈ P.R) (X : V) : dot ϑ P.proj q (P.proj q X) =
    -P.g q.1 X (P.W ϑ q) • P.N q := by
  have h := laws hq
  rw [dot_proj ϑ hq,show P.g q.1 (P.proj q X) (P.N q) = 0 from h.pair_N X,zero_smul,sub_zero,
    show P.g q.1 (P.proj q X) (P.W ϑ q) = P.g q.1 X (P.proj q (P.W ϑ q)) from h.proj_symm X _,
    proj_W ϑ hq]

/-! ### Part (b) -/

theorem dot_delta (hq : q ∈ P.R) :
    dot ϑ (fun q => (P.jet q).delta) q = 2 * (P.jet q).kappa (P.W ϑ q) := by
  have h := Patch.dot_apply₂ ϑ smooth_k smooth_N smooth_N hq
  rw [dot_k,zero_apply,zero_apply,zero_add] at h
  have hs : (P.jet q).k (P.W ϑ q) (P.N q) = (P.jet q).k (P.N q) (P.W ϑ q) :=
    (laws hq).k_symm (by rw [(laws hq).symm]; exact W_T ϑ hq) (laws hq).TN
  have hk : (P.jet q).kappa (P.W ϑ q) = (P.jet q).k (P.N q) (P.W ϑ q) :=
    congrArg (fun X => (P.jet q).k (P.N q) X) (proj_W ϑ hq)
  rw [hk]
  refine h.trans ?_
  change (P.jet q).k (P.W ϑ q) (P.N q) + (P.jet q).k (P.N q) (P.W ϑ q) = _
  rw [hs]
  ring

theorem dot_qn (hq : q ∈ P.R) :
    dot ϑ (fun q => (P.jet q).qn) q = (P.jet q).v (P.W ϑ q) := by
  have h := Patch.dot_apply ϑ smooth_dn smooth_N hq
  rw [dot_dn,zero_apply,zero_add] at h
  exact h.trans (congrArg (P.jet q).dn (proj_W ϑ hq).symm)

theorem dot_d (hq : q ∈ P.R) : dot ϑ (fun q => (P.jet q).d) q =
    (P.jet q).kappa (P.W ϑ q) + (P.jet q).U (P.W ϑ q) := by
  refine (Patch.dot_sub ϑ smooth_delta smooth_qn hq).trans ?_
  rw [dot_delta ϑ hq,dot_qn ϑ hq,Jet.U_apply]
  ring

theorem dot_nu (hq : q ∈ P.R) : dot ϑ (fun q => (P.jet q).nu) q =
    2 * (P.jet q).kappa (P.W ϑ q) + (P.jet q).v (P.W ϑ q) := by
  refine (Patch.dot_add ϑ smooth_delta smooth_qn hq).trans ?_
  rw [dot_delta ϑ hq,dot_qn ϑ hq]

/-! ### The full derivatives in part (c) -/

theorem dot_kappa (hq : q ∈ P.R) (X : V) : dot ϑ (fun q => (P.jet q).kappa) q X =
    (P.jet q).eta (P.W ϑ q) X - (P.jet q).delta * P.g q.1 (P.W ϑ q) X -
      (P.jet q).kappa (P.W ϑ q) * P.g q.1 (P.N q) X := by
  rw [← Patch.dot_at ϑ smooth_kappa hq]
  have h := Patch.dot_apply₂ ϑ smooth_k smooth_N (smooth_proj.at X) hq
  rw [dot_k,zero_apply,zero_apply,zero_add,Patch.dot_at ϑ smooth_proj hq,dot_proj ϑ hq] at h
  refine h.trans ?_
  have he : (P.jet q).eta (P.W ϑ q) X = (P.jet q).k (P.W ϑ q) (P.proj q X) := by
    rw [Jet.eta_apply]
    exact congrArg (fun Y => (P.jet q).k Y (P.proj q X)) (proj_W ϑ hq)
  have hk : (P.jet q).kappa (P.W ϑ q) = (P.jet q).k (P.N q) (P.W ϑ q) :=
    congrArg (fun X => (P.jet q).k (P.N q) X) (proj_W ϑ hq)
  rw [he,hk,P.symm _ hq.1 (P.W ϑ q),P.symm _ hq.1 (P.N q)]
  simp only [map_sub,map_smul,smul_eq_mul]
  change (P.jet q).k (P.W ϑ q) (P.proj q X) + (_ * (P.jet q).k (P.N q) (P.N q) - _) =
    _ - (P.jet q).k (P.N q) (P.N q) * _ - _
  ring

theorem dot_v (hq : q ∈ P.R) (X : V) : dot ϑ (fun q => (P.jet q).v) q X =
    -((P.jet q).qn * P.g q.1 (P.W ϑ q) X) - (P.jet q).v (P.W ϑ q) * P.g q.1 (P.N q) X := by
  rw [← Patch.dot_at ϑ smooth_v hq]
  have h := Patch.dot_apply ϑ smooth_dn (smooth_proj.at X) hq
  rw [dot_dn,zero_apply,zero_add,Patch.dot_at ϑ smooth_proj hq,dot_proj ϑ hq] at h
  refine h.trans ?_
  have hv : (P.jet q).v (P.W ϑ q) = (P.jet q).dn (P.W ϑ q) := congrArg _ (proj_W ϑ hq)
  rw [hv,P.symm _ hq.1 (P.W ϑ q),P.symm _ hq.1 (P.N q)]
  simp only [map_sub,map_smul,smul_eq_mul]
  change _ * (P.jet q).dn (P.N q) - _ = -((P.jet q).dn (P.N q) * _) - _
  ring

end Curvature.Optical.AngularGeometry.LocalOptics
