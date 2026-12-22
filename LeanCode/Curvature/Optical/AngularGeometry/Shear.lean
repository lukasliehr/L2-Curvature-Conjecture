import Curvature.Optical.AngularGeometry.CurvatureAngular
import Curvature.Optical.AngularGeometry.Commutator
import Curvature.Optical.AngularGeometry.Lapse

/-!
# Transport of the angular derivatives of `χ` and `ζ`

`st:first-angular:CZ-lemma` in a chart. The Riccati equation and the outgoing torsion
equation are differentiated in the angle by the product rules, and the commutator moves the
angular derivative inside. The curvature terms are the tensors of `CurvatureAngular`.
-/

open Filter Set Module
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.LocalOptics

open Chart (Form Lin)

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (P : LocalOptics V Θ) {q : V × Θ} (ϑ : Θ)

/-- The projected angular derivative `C = 𝔡χ`. -/
def dchi (q : V × Θ) : Form V := P.dang₂ ϑ (fun q => (P.jet q).chi) q

/-- The projected angular derivative `Z = 𝔡ζ`. -/
def dzeta (q : V × Θ) : V →L[ℝ] ℝ := P.dang₁ ϑ (fun q => (P.jet q).zeta) q

/-- The action `J_{W,U}` on bilinear forms. -/
def J₂ (q : V × Θ) (A : Form V) : Form V := untwo (P.J ϑ q (two A))

/-- The action `J_{W,U}` on covectors. -/
def J₁ (q : V × Θ) (a : V →L[ℝ] ℝ) : V →L[ℝ] ℝ := unone (P.J ϑ q (one a))

variable {P} {a c : V × Θ → V →L[ℝ] ℝ} {A C : V × Θ → Form V}

theorem J₁_apply (q : V × Θ) (a : V →L[ℝ] ℝ) (X : V) : P.J₁ ϑ q a X =
    P.g q.1 (P.W ϑ q) X * a (P.sharp q (P.jet q).U) - (P.jet q).U X * a (P.W ϑ q) := by
  rw [J₁,unone_apply,J,action_apply,Fin.sum_univ_one]
  rfl

theorem J₂_apply (q : V × Θ) (A : Form V) (X Y : V) : P.J₂ ϑ q A X Y =
    P.g q.1 (P.W ϑ q) X * A (P.sharp q (P.jet q).U) Y - (P.jet q).U X * A (P.W ϑ q) Y +
      (P.g q.1 (P.W ϑ q) Y * A X (P.sharp q (P.jet q).U) -
        (P.jet q).U Y * A X (P.W ϑ q)) := by
  rw [J₂,untwo_apply,J,action_apply,Fin.sum_univ_two]
  rfl

/-! ### Linear combinations -/

theorem Screen.neg_one (ha : P.Screen (fun q => one (a q))) :
    P.Screen (fun q => one (-a q)) :=
  screen_one ha.smooth_one.neg fun q hq X => by
    rw [neg_apply,neg_apply,ha.proj_one hq]

theorem Screen.sub_one (ha : P.Screen (fun q => one (a q))) (hc : P.Screen (fun q => one (c q))) :
    P.Screen (fun q => one (a q - c q)) :=
  screen_one (ha.smooth_one.sub hc.smooth_one) fun q hq X => by
    rw [sub_apply,sub_apply,ha.proj_one hq,hc.proj_one hq]

theorem Screen.add_one (ha : P.Screen (fun q => one (a q))) (hc : P.Screen (fun q => one (c q))) :
    P.Screen (fun q => one (a q + c q)) :=
  screen_one (ha.smooth_one.add hc.smooth_one) fun q hq X => by
    rw [add_apply,add_apply,ha.proj_one hq,hc.proj_one hq]

theorem dang₁_neg (ha : P.Screen (fun q => one (a q))) (hq : q ∈ P.R) :
    P.dang₁ ϑ (fun q => -a q) q = -P.dang₁ ϑ a q := by
  ext X
  rw [dang₁_apply ϑ ha.neg_one hq,Patch.dot_neg ϑ ha.smooth_one hq,neg_apply,neg_apply,
    dang₁_apply ϑ ha hq]

theorem dang₁_sub (ha : P.Screen (fun q => one (a q))) (hc : P.Screen (fun q => one (c q)))
    (hq : q ∈ P.R) : P.dang₁ ϑ (fun q => a q - c q) q = P.dang₁ ϑ a q - P.dang₁ ϑ c q := by
  ext X
  rw [dang₁_apply ϑ (ha.sub_one hc) hq,Patch.dot_sub ϑ ha.smooth_one hc.smooth_one hq,sub_apply,
    sub_apply,dang₁_apply ϑ ha hq,dang₁_apply ϑ hc hq]

variable [CompleteSpace V]

theorem Screen.neg_two (hA : P.Screen (fun q => two (A q))) : P.Screen (fun q => two (-A q)) :=
  screen_two hA.smooth_two.neg
    (fun q hq X Y => by rw [neg_apply,neg_apply,neg_apply,neg_apply,hA.left hq])
    fun q hq X Y => by rw [neg_apply,neg_apply,neg_apply,hA.right hq]

theorem Screen.sub_two (hA : P.Screen (fun q => two (A q))) (hC : P.Screen (fun q => two (C q))) :
    P.Screen (fun q => two (A q - C q)) :=
  screen_two (hA.smooth_two.sub hC.smooth_two)
    (fun q hq X Y => by rw [sub_apply,sub_apply,sub_apply,sub_apply,hA.left hq,hC.left hq])
    fun q hq X Y => by rw [sub_apply,sub_apply,sub_apply,hA.right hq,hC.right hq]

theorem dang₂_neg (hA : P.Screen (fun q => two (A q))) (hq : q ∈ P.R) :
    P.dang₂ ϑ (fun q => -A q) q = -P.dang₂ ϑ A q := by
  ext X Y
  rw [dang₂_apply ϑ hA.neg_two hq,Patch.dot_neg ϑ hA.smooth_two hq,neg_apply,neg_apply,
    neg_apply,neg_apply,dang₂_apply ϑ hA hq]

theorem dang₂_sub (hA : P.Screen (fun q => two (A q))) (hC : P.Screen (fun q => two (C q)))
    (hq : q ∈ P.R) : P.dang₂ ϑ (fun q => A q - C q) q = P.dang₂ ϑ A q - P.dang₂ ϑ C q := by
  ext X Y
  rw [dang₂_apply ϑ (hA.sub_two hC) hq,Patch.dot_sub ϑ hA.smooth_two hC.smooth_two hq,sub_apply,
    sub_apply,sub_apply,sub_apply,dang₂_apply ϑ hA hq,dang₂_apply ϑ hC hq]

theorem Screen.smul_two {f : V × Θ → ℝ} (hf : P.Smooth f) (hA : P.Screen (fun q => two (A q))) :
    P.Screen (fun q => two (f q • A q)) :=
  screen_two (hf.smul hA.smooth_two)
    (fun q hq X Y => by rw [smul_apply,smul_apply,smul_apply,smul_apply,hA.left hq])
    fun q hq X Y => by rw [smul_apply,smul_apply,smul_apply,hA.right hq]

/-! ### The commutator on forms -/

theorem commutator₁ (ha : P.Screen (fun q => one (a q))) (hq : q ∈ P.R) :
    P.dang₁ ϑ (fun q => P.DP₁ a q (P.L q)) q - P.DP₁ (P.dang₁ ϑ a) q (P.L q) =
      P.DP₁ a q (P.W ϑ q) + P.J₁ ϑ q (a q) := by
  have h := congrArg unone (commutator ϑ ha hq)
  rw [map_sub,map_add] at h
  simpa only [dang₁,DP₁,one_unone,J₁] using h

theorem commutator₂ (hA : P.Screen (fun q => two (A q))) (hq : q ∈ P.R) :
    P.dang₂ ϑ (fun q => P.DP₂ A q (P.L q)) q - P.DP₂ (P.dang₂ ϑ A) q (P.L q) =
      P.DP₂ A q (P.W ϑ q) + P.J₂ ϑ q (A q) := by
  have h := congrArg untwo (commutator ϑ hA hq)
  rw [map_sub,map_add] at h
  simpa only [dang₂,DP₂,two_untwo,J₂] using h

omit [CompleteSpace V] in
theorem dang₁_congr (h : EqOn a c P.R) (hq : q ∈ P.R) : P.dang₁ ϑ a q = P.dang₁ ϑ c q :=
  congrArg unone (dang_congr ϑ (fun _ hw => congrArg one (h hw)) hq)

omit [CompleteSpace V] in
theorem dang₂_congr (h : EqOn A C P.R) (hq : q ∈ P.R) : P.dang₂ ϑ A q = P.dang₂ ϑ C q :=
  congrArg untwo (dang_congr ϑ (fun _ hw => congrArg two (h hw)) hq)

/-! ### The two transport equations -/

variable [FiniteDimensional ℝ V] {L : V ≃ₗ[ℝ] Dual ℝ V} {o : Orientation ℝ V Slot}
    {b : Basis Slot ℝ V}

/-- The transport equation for `C = 𝔡χ`. -/
theorem transport_dchi (h : P.Frame q L o b)
    (hv : ∀ z ∈ P.interiorSet, Chart.ricci P.g z = 0) (hq : q ∈ P.R) :
    P.DP₂ (P.dchi ϑ) q (P.L q) =
      -P.DP₂ (fun q => (P.jet q).chi) q (P.W ϑ q) - P.mul q (P.dchi ϑ q) (P.jet q).chi -
        P.mul q (P.jet q).chi (P.dchi ϑ q) - (P.jet q).d • P.dchi ϑ q -
          ((P.jet q).kappa (P.W ϑ q) + (P.jet q).U (P.W ϑ q)) • (P.jet q).chi -
            P.J₂ ϑ q (P.jet q).chi - P.curvAlpha ϑ q := by
  have hχ := screen_chi (P := P)
  have hm := screen_mul hχ hχ
  have hd := Screen.smul_two smooth_d hχ
  have hα := screen_alpha (P := P)
  have hc := commutator₂ ϑ hχ hq
  have he : P.dang₂ ϑ (fun q => P.DP₂ (fun q => (P.jet q).chi) q (P.L q)) q =
      P.dang₂ ϑ (fun q => -P.mul q (P.jet q).chi (P.jet q).chi - (P.jet q).d • (P.jet q).chi -
        P.alpha q) q := dang₂_congr ϑ (fun _ hw => riccati hw) hq
  rw [he,dang₂_sub ϑ (hm.neg_two.sub_two hd) hα hq,dang₂_sub ϑ hm.neg_two hd hq,
    dang₂_neg ϑ hm hq,dang_mul ϑ hχ hχ hq,dang₂_smul ϑ smooth_d hχ hq,dot_d ϑ hq,
    h.dang_alpha ϑ hv hq] at hc
  change _ - P.DP₂ (P.dchi ϑ) q (P.L q) = _ at hc
  rw [← sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp hc)]
  change _ - (_ + _) = _
  simp only [dchi]
  abel

/-- The transport equation for `Z = 𝔡ζ`. -/
theorem transport_dzeta (h : P.Frame q L o b)
    (hv : ∀ z ∈ P.interiorSet, Chart.ricci P.g z = 0) (hq : q ∈ P.R) :
    P.DP₁ (P.dzeta ϑ) q (P.L q) =
      -P.DP₁ (fun q => (P.jet q).zeta) q (P.W ϑ q) - P.J₁ ϑ q (P.jet q).zeta -
        P.mulV q (P.dchi ϑ q) ((P.jet q).U + (P.jet q).zeta) -
          P.mulV q (P.jet q).chi (P.dzeta ϑ q + (P.jet q).eta (P.W ϑ q) -
            (P.jet q).d • P.g q.1 (P.W ϑ q)) - P.curvBeta ϑ L o q := by
  have hχ := screen_chi (P := P)
  have hs := (screen_U (P := P)).add_one screen_zeta
  have hm := screen_mulV hχ hs
  have hβ := screen_beta (P := P)
  have hc := commutator₁ ϑ (screen_zeta (P := P)) hq
  have he : P.dang₁ ϑ (fun q => P.DP₁ (fun q => (P.jet q).zeta) q (P.L q)) q =
      P.dang₁ ϑ (fun q => -P.mulV q (P.jet q).chi ((P.jet q).U + (P.jet q).zeta) - P.beta q) q :=
    dang₁_congr ϑ (fun _ hw => torsion hw) hq
  rw [he,dang₁_sub ϑ hm.neg_one hβ hq,dang₁_neg ϑ hm hq,dang_mulV ϑ hχ hs hq,
    dang₁_add ϑ screen_U screen_zeta hq,dang_U ϑ hq,h.dang_beta ϑ hv hq] at hc
  change _ - P.DP₁ (P.dzeta ϑ) q (P.L q) = _ at hc
  have hu : (P.jet q).eta (P.W ϑ q) - (P.jet q).d • P.g q.1 (P.W ϑ q) + P.dzeta ϑ q =
      P.dzeta ϑ q + (P.jet q).eta (P.W ϑ q) - (P.jet q).d • P.g q.1 (P.W ϑ q) := by abel
  rw [← sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp hc),← hu]
  simp only [dchi,dzeta]
  abel

end Curvature.Optical.AngularGeometry.LocalOptics
