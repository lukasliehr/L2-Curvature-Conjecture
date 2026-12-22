import Curvature.Optical.AngularGeometry.CurvatureVariation

/-!
# The projected angular derivatives of `α` and `β`

For `st:first-angular:CZ-lemma`. At a fixed spacetime point the projected extensions of `α`
and `β` depend on the angle only through the unit normal. The chain rule and the pointwise
variation `st:a16-null-curvature:angular` give `𝔡α` and `𝔡β` as tensors, with their lengths.
-/

open Filter Set Module
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.LocalOptics

open Chart (Form Lin)
open Bel (value volume)
open Bel.Null (Index Vector Square axis outgoing incoming vectorSq squareSq)
open NullCurvature

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {P : LocalOptics V Θ} {q : V × Θ} (ϑ : Θ)
    {L : V ≃ₗ[ℝ] Dual ℝ V} {o : Orientation ℝ V Slot} {b : Basis Slot ℝ V}

theorem screen_beta : P.Screen (fun q => one (P.beta q)) := by
  have hR : P.Smooth (fun q => P.Rop q.1) := .lift P.toLocalMetric.smooth_Rop
  have hg : P.Smooth (fun q => (P.g q.1).flip (P.B q)) :=
    P.toLocalMetric.smooth_metric.flip.apply smooth_B
  have h : P.Smooth (fun q => ((P.Rop q.1).flip (P.L q)).flip (P.L q)) :=
    (hR.flip.apply smooth_L).flip.apply smooth_L
  refine screen_one (((Patch.Smooth.const (1/2:ℝ)).smul (hg.comp h)).comp smooth_proj)
    fun q hq X => ?_
  rw [beta_apply,beta_apply,proj_proj hq]

variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private theorem chain {φ : V → ℝ} {D : V →L[ℝ] ℝ} {f : V × Θ → ℝ} (hq : q ∈ P.R)
    (hD : HasFDerivAt φ D (P.N q)) (hf : ∀ ξ, f (q.1,ξ) = φ (P.N (q.1,ξ))) :
    dot ϑ f q = D (P.W ϑ q) := by
  have hN := (smooth_N (P := P)).angle hq
  have h : HasFDerivAt (fun ξ => f (q.1,ξ)) _ q.2 :=
    (HasFDerivAt.comp q.2 hD hN).congr_of_eventuallyEq (.of_forall hf)
  rw [dot,h.fderiv,W,dot,hN.fderiv]
  rfl

omit [CompleteSpace V] in
private theorem fixed_alpha (ξ : Θ) (X Y : V) : P.alpha (q.1,ξ) X Y =
    extAlpha (P.curv q.1) (P.g q.1) (P.T q.1) X Y (P.N (q.1,ξ)) := by
  rw [alpha_value,extAlpha,show P.T q.1 + P.N (q.1,ξ) = P.L (q.1,ξ) by simp [N]]
  rfl

omit [CompleteSpace V] in
private theorem fixed_beta (ξ : Θ) (X : V) : P.beta (q.1,ξ) X =
    extBeta (P.curv q.1) (P.g q.1) (P.T q.1) X (P.N (q.1,ξ)) := by
  rw [beta_value,extBeta,show P.T q.1 + P.N (q.1,ξ) = P.L (q.1,ξ) by simp [N]]
  rfl

namespace Frame

variable (h : P.Frame q L o b) (hv : ∀ z ∈ P.interiorSet, Chart.ricci P.g z = 0) (hq : q ∈ P.R)
include h hv hq

omit [FiniteDimensional ℝ V] hv in
/-- The angular normal has no component along the two unit normals. -/
theorem W_perp : P.g q.1 (P.W ϑ q) (b 0) = 0 ∧ P.g q.1 (P.W ϑ q) (b 3) = 0 := by
  rw [h.time,h.normal]
  exact ⟨W_T ϑ hq,W_N ϑ hq⟩

/-- The components of `𝔡α` in a positive screen frame. -/
theorem dang_alpha_row (a c : Index) : P.dang₂ ϑ P.alpha q (axis b a) (axis b c) =
    rowAlpha (fun a => P.g q.1 (P.W ϑ q) (axis b a)) (fun a => P.beta q (axis b a)) a c := by
  have hw := LocalMetric.weyl (P := P.toLocalMetric) hv hq.1 h.flat h.frame
  obtain ⟨D,hD,hD'⟩ := (rows (P.riem q.1) hw h.flat (P.symm _ hq.1) h.frame h.orientation).1 a c
  rw [h.time,h.normal] at hD
  have hs := screen_alpha (P := P)
  rw [dang₂_apply ϑ hs hq,h.screen,h.screen,← Patch.dot_at ϑ hs.smooth_two hq,
    ← Patch.dot_at ϑ (hs.smooth_two.at _) hq,
    chain ϑ hq hD fun ξ => fixed_alpha ξ (axis b a) (axis b c),
    hD' _ (h.W_perp ϑ hq).1 (h.W_perp ϑ hq).2]
  exact congrArg (fun β => rowAlpha _ β a c) (funext fun a => (h.beta a).symm)

/-- The components of `𝔡β` in a positive screen frame. -/
theorem dang_beta_row (a : Index) : P.dang₁ ϑ P.beta q (axis b a) =
    rowBeta (fun a => P.g q.1 (P.W ϑ q) (axis b a)) (P.rho q) (P.sigma L o q)
      (.of fun a c => P.alpha q (axis b a) (axis b c)) a := by
  have hw := LocalMetric.weyl (P := P.toLocalMetric) hv hq.1 h.flat h.frame
  obtain ⟨D,hD,hD'⟩ := (rows (P.riem q.1) hw h.flat (P.symm _ hq.1) h.frame h.orientation).2 a
  rw [h.time,h.normal] at hD
  have hs := screen_beta (P := P)
  rw [dang₁_apply ϑ hs hq,h.screen,← Patch.dot_at ϑ hs.smooth_one hq,
    chain ϑ hq hD fun ξ => fixed_beta ξ (axis b a),
    hD' _ (h.W_perp ϑ hq).1 (h.W_perp ϑ hq).2,h.rho,h.sigma]
  exact congrArg (fun α => rowBeta _ _ _ α a) (Matrix.ext fun a c => (h.alpha a c).symm)

omit [FiniteDimensional ℝ V] hv in
private theorem W_sum (a : V →L[ℝ] ℝ) :
    a (P.W ϑ q) = ∑ j, P.g q.1 (P.W ϑ q) (axis b j) * a (axis b j) := by
  have he := vector_eq (G := P.g q.1) h.flat h.frame (h.W_perp ϑ hq).1 (h.W_perp ϑ hq).2
  conv_lhs => rw [he]
  rw [vector,map_add,map_smul,map_smul,Fin.sum_univ_two,smul_eq_mul,smul_eq_mul]

omit [FiniteDimensional ℝ V] hv in
theorem curvAlpha_row (a c : Index) : P.curvAlpha ϑ q (axis b a) (axis b c) =
    rowAlpha (fun a => P.g q.1 (P.W ϑ q) (axis b a)) (fun a => P.beta q (axis b a)) a c := by
  rw [rowAlpha,← h.W_sum ϑ hq,← h.gamma]
  change 2 * (P.g q.1 (P.W ϑ q) (axis b a) * P.beta q (axis b c) +
    P.beta q (axis b a) * P.g q.1 (P.W ϑ q) (axis b c) -
      P.beta q (P.W ϑ q) * (P.jet q).gamma (axis b a) (axis b c)) = _
  ring

omit hv in
theorem curvBeta_row (a : Index) : P.curvBeta ϑ L o q (axis b a) =
    rowBeta (fun a => P.g q.1 (P.W ϑ q) (axis b a)) (P.rho q) (P.sigma L o q)
      (.of fun a c => P.alpha q (axis b a) (axis b c)) a := by
  have ha := h.W_sum ϑ hq (P.alpha q (axis b a))
  change (1/2:ℝ) * ((3 * P.rho q) * P.g q.1 (P.W ϑ q) (axis b a) +
    (3 * P.sigma L o q) * P.rotated L o q (P.W ϑ q) (axis b a) -
      P.alpha q (axis b a) (P.W ϑ q)) = _
  rw [h.rotated_sum (proj_W ϑ hq) a hq,ha,rowBeta]
  simp only [Matrix.of_apply,mul_comm]

/-- The angular derivative of `α` is `2(W♭⊗β+β⊗W♭-β(W)γ)`. -/
theorem dang_alpha : P.dang₂ ϑ P.alpha q = P.curvAlpha ϑ q := by
  have hd := (screen_alpha (P := P)).dang_two ϑ
  have hβ (X : V) : P.beta q (P.proj q X) = P.beta q X := (screen_beta (P := P)).proj_one hq X
  have hw (X : V) : P.g q.1 (P.W ϑ q) (P.proj q X) = P.g q.1 (P.W ϑ q) X := by
    rw [show P.g q.1 (P.W ϑ q) (P.proj q X) = P.g q.1 (P.proj q (P.W ϑ q)) X from
      ((laws hq).proj_symm _ X).symm,proj_W ϑ hq]
  refine h.ext_two (fun X Y => hd.proj_two hq X Y) (fun X Y => ?_)
    fun a c => (h.dang_alpha_row ϑ hv hq a c).trans (h.curvAlpha_row ϑ hq a c).symm
  change 2 * (P.g q.1 (P.W ϑ q) (P.proj q X) * P.beta q (P.proj q Y) +
    P.beta q (P.proj q X) * P.g q.1 (P.W ϑ q) (P.proj q Y) -
      P.beta q (P.W ϑ q) * P.g q.1 (P.proj q (P.proj q X)) (P.proj q (P.proj q Y))) =
    2 * (P.g q.1 (P.W ϑ q) X * P.beta q Y + P.beta q X * P.g q.1 (P.W ϑ q) Y -
      P.beta q (P.W ϑ q) * P.g q.1 (P.proj q X) (P.proj q Y))
  rw [hβ,hβ,hw,hw,proj_proj hq,proj_proj hq]

/-- The angular derivative of `β` is `½(3ρW_A+3σε_{AJ}W_J-α_{AJ}W_J)`. -/
theorem dang_beta : P.dang₁ ϑ P.beta q = P.curvBeta ϑ L o q := by
  have hd := (screen_beta (P := P)).dang_one ϑ
  have hw (X : V) : P.g q.1 (P.W ϑ q) (P.proj q X) = P.g q.1 (P.W ϑ q) X := by
    rw [show P.g q.1 (P.W ϑ q) (P.proj q X) = P.g q.1 (P.proj q (P.W ϑ q)) X from
      ((laws hq).proj_symm _ X).symm,proj_W ϑ hq]
  have hr (X : V) : P.rotated L o q (P.W ϑ q) (P.proj q X) = P.rotated L o q (P.W ϑ q) X := by
    have hz (Y Z : V) (hY : Y = P.T q.1 ∨ Y = P.N q) : volume L o ![P.T q.1,P.N q,Y,Z] = 0 := by
      rcases hY with rfl | rfl
      · exact (volume L o).map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
      · exact (volume L o).map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
    have ht : P.rotated L o q (P.W ϑ q) (P.T q.1) = 0 := by
      rw [rotated_apply]; exact hz _ _ (.inl rfl)
    have hn : P.rotated L o q (P.W ϑ q) (P.N q) = 0 := by
      rw [rotated_apply]; exact hz _ _ (.inr rfl)
    rw [proj_apply,map_sub,map_add,map_smul,map_smul,ht,hn,smul_zero,smul_zero,add_zero,sub_zero]
  refine h.ext_one (fun X => hd.proj_one hq X) (fun X => ?_)
    fun a => (h.dang_beta_row ϑ hv hq a).trans (h.curvBeta_row ϑ hq a).symm
  change (1/2:ℝ) * ((3 * P.rho q) * P.g q.1 (P.W ϑ q) (P.proj q X) +
    (3 * P.sigma L o q) * P.rotated L o q (P.W ϑ q) (P.proj q X) -
      P.alpha q (P.proj q X) (P.W ϑ q)) = (1/2:ℝ) * ((3 * P.rho q) * P.g q.1 (P.W ϑ q) X +
    (3 * P.sigma L o q) * P.rotated L o q (P.W ϑ q) X - P.alpha q X (P.W ϑ q))
  rw [hw,hr,(screen_alpha (P := P)).left hq]

omit [FiniteDimensional ℝ V] hv in
/-- The curvature term in the equation for `C` has length `2√2|W||β|`. -/
theorem curvAlpha_length : √(squareSq (.of fun a c => P.curvAlpha ϑ q (axis b a) (axis b c))) =
    2 * √2 * √(vectorSq fun a => P.g q.1 (P.W ϑ q) (axis b a)) *
      √(vectorSq fun a => P.beta q (axis b a)) := by
  simp only [h.curvAlpha_row ϑ hq]
  exact rowAlpha_length _ _

omit hv in
/-- The curvature term in the equation for `Z` has length at most `3/2|W|(|ρ|+|σ|+|α|)`. -/
theorem curvBeta_length : √(vectorSq fun a => P.curvBeta ϑ L o q (axis b a)) ≤
    3/2 * √(vectorSq fun a => P.g q.1 (P.W ϑ q) (axis b a)) * (|P.rho q| + |P.sigma L o q| +
      √(squareSq (.of fun a c => P.alpha q (axis b a) (axis b c)))) := by
  simp only [h.curvBeta_row ϑ hq]
  exact rowBeta_length _ _ _ _

end Frame
end Curvature.Optical.AngularGeometry.LocalOptics
