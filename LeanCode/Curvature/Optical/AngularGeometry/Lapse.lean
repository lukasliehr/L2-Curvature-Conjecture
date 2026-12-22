import Curvature.Optical.AngularGeometry.Normal

/-!
# The angular derivative of the null lapse

`st:first-angular:q-lemma` in a chart. The transport equation is the angular derivative
of `Lb = -bd`. The section gradient of `b` is `b(ζ-κ)`, and its two projected angular
derivatives give the gradient of `d_ω b`.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.LocalOptics

open Chart (Form Lin)

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {P : LocalOptics V Θ} {q : V × Θ} (ϑ : Θ)
    {a c : V × Θ → V →L[ℝ] ℝ} {A C : V × Θ → Form V} {f : V × Θ → ℝ}

theorem dang₁_smul (hf : P.Smooth f) (ha : P.Screen (fun q => one (a q))) (hq : q ∈ P.R) :
    P.dang₁ ϑ (fun q => f q • a q) q = dot ϑ f q • a q + f q • P.dang₁ ϑ a q := by
  have h := dang_smul ϑ hf ha hq
  simp only [← map_smul] at h
  rw [dang₁,h,map_add,map_smul unone,unone_one]
  rfl

theorem dang₁_add (ha : P.Screen (fun q => one (a q))) (hc : P.Screen (fun q => one (c q)))
    (hq : q ∈ P.R) :
    P.dang₁ ϑ (fun q => a q + c q) q = P.dang₁ ϑ a q + P.dang₁ ϑ c q := by
  have h := dang_add ϑ ha hc hq
  simp only [← map_add] at h
  rw [dang₁,h,map_add]
  rfl

theorem dang₂_smul (hf : P.Smooth f) (hA : P.Screen (fun q => two (A q))) (hq : q ∈ P.R) :
    P.dang₂ ϑ (fun q => f q • A q) q = dot ϑ f q • A q + f q • P.dang₂ ϑ A q := by
  have h := dang_smul ϑ hf hA hq
  simp only [← map_smul] at h
  rw [dang₂,h,map_add,map_smul untwo,untwo_two]
  rfl

theorem dang₂_add (hA : P.Screen (fun q => two (A q))) (hC : P.Screen (fun q => two (C q)))
    (hq : q ∈ P.R) :
    P.dang₂ ϑ (fun q => A q + C q) q = P.dang₂ ϑ A q + P.dang₂ ϑ C q := by
  have h := dang_add ϑ hA hC hq
  simp only [← map_add] at h
  rw [dang₂,h,map_add]
  rfl

variable [CompleteSpace V]

omit [CompleteSpace V] in
/-- The differential of `b` in terms of that of `log b`. -/
theorem D_b (hq : q ∈ P.R) : P.D P.b q = P.b q • (P.jet q).db := by
  have h : P.D P.logb q = (P.b q)⁻¹ • P.D P.b q := Patch.D_log smooth_b hq (b_pos hq).ne'
  change _ = P.b q • P.D P.logb q
  rw [h,smul_smul,mul_inv_cancel₀ (b_pos hq).ne',one_smul]

/-- The transport equation `Lb = -bd`. -/
theorem transport_b (hq : q ∈ P.R) : P.D P.b q (P.L q) = -(P.b q*(P.jet q).d) := by
  have h := (laws hq).generator.2
  rw [jet_L] at h
  rw [D_b hq,smul_apply,h,smul_eq_mul]
  ring

omit [CompleteSpace V] in
/-- The section gradient `∇̸b = b(ζ-κ)`. -/
theorem gradP_b (hq : q ∈ P.R) :
    P.gradP P.b q = P.b q • ((P.jet q).zeta - (P.jet q).kappa) := by
  ext X
  rw [gradP,D_b hq]
  change P.b q * (P.jet q).db (P.proj q X) = P.b q * ((P.jet q).zeta X - (P.jet q).kappa X)
  rw [Jet.zeta_apply]
  change _ = P.b q * ((P.jet q).kappa X + (P.jet q).db (P.proj q X) - _)
  ring

/-- `Lq = -dq - b(ζ+U)(W)` for `q = d_ω b`. -/
theorem transport_bdot (hq : q ∈ P.R) : P.D (P.bdot ϑ) q (P.L q) =
    -((P.jet q).d * P.bdot ϑ q) -
      P.b q * ((P.jet q).zeta (P.W ϑ q) + (P.jet q).U (P.W ϑ q)) := by
  have h := Patch.dot_along ϑ smooth_b smooth_L hq
  have he : dot ϑ (fun q => P.D P.b q (P.L q)) q = dot ϑ (fun q => -(P.b q*(P.jet q).d)) q :=
    Patch.dot_congr ϑ (fun w hw => transport_b hw) hq
  have hW : P.D P.b q (P.W ϑ q) =
      P.b q * ((P.jet q).zeta (P.W ϑ q) - (P.jet q).kappa (P.W ϑ q)) := by
    have hg := DFunLike.congr_fun (gradP_b hq) (P.W ϑ q)
    change P.D P.b q (P.proj q (P.W ϑ q)) = _ at hg
    rwa [proj_W ϑ hq] at hg
  change dot ϑ (fun q => P.D P.b q (P.L q)) q = P.D P.b q (dot ϑ P.L q) + P.D (P.bdot ϑ) q (P.L q)
    at h
  rw [he,Patch.dot_neg ϑ (smooth_b.mul smooth_d) hq,Patch.dot_mul ϑ smooth_b smooth_d hq,
    dot_d ϑ hq,dot_L ϑ hq,hW] at h
  change -(P.bdot ϑ q * _ + _) = _ at h
  linarith

/-- `𝔡(∇̸b) = ∇̸q - (Nb)W♭`. -/
theorem dang_gradP_b (hq : q ∈ P.R) : P.dang₁ ϑ (P.gradP P.b) q =
    P.gradP (P.bdot ϑ) q - P.D P.b q (P.N q) • P.g q.1 (P.W ϑ q) :=
  dang_gradP ϑ smooth_b hq

/-- `∇̸q = (Nb+bδ)W♭ + q(ζ-κ) + b(Z-η(W,·))`. -/
theorem gradP_bdot (hq : q ∈ P.R) : P.gradP (P.bdot ϑ) q =
    (P.D P.b q (P.N q) + P.b q*(P.jet q).delta) • P.g q.1 (P.W ϑ q) +
      P.bdot ϑ q • ((P.jet q).zeta - (P.jet q).kappa) +
        P.b q • (P.dang₁ ϑ (fun q => (P.jet q).zeta) q - (P.jet q).eta (P.W ϑ q)) := by
  have hz := screen_zeta (P := P)
  have hk := screen_kappa (P := P)
  have hk' : P.Screen (fun q => one ((-1:ℝ) • (P.jet q).kappa)) :=
    screen_one ((Patch.Smooth.const (-1:ℝ)).smul smooth_kappa) fun q hq X => by
      rw [smul_apply,smul_apply,show (P.jet q).kappa (P.proj q X) = _ from (laws hq).kappa_proj X]
  have hs : P.Screen (fun q => one ((P.jet q).zeta + (-1:ℝ) • (P.jet q).kappa)) :=
    screen_one (smooth_zeta.add ((Patch.Smooth.const (-1:ℝ)).smul smooth_kappa)) fun q hq X => by
      rw [add_apply,add_apply,smul_apply,smul_apply,
        show (P.jet q).kappa (P.proj q X) = _ from (laws hq).kappa_proj X,
        show (P.jet q).zeta (P.proj q X) = _ from (laws hq).zeta_proj X]
  have he : EqOn (fun q => one (P.gradP P.b q))
      (fun q => one (P.b q • ((P.jet q).zeta + (-1:ℝ) • (P.jet q).kappa))) P.R := fun w hw => by
    refine congrArg one ?_
    rw [gradP_b hw]
    module
  have h1 : P.dang₁ ϑ (P.gradP P.b) q = P.dang₁ ϑ (fun q => P.b q •
      ((P.jet q).zeta + (-1:ℝ) • (P.jet q).kappa)) q :=
    congrArg unone (dang_congr ϑ he hq)
  have h2 := dang_gradP_b ϑ hq
  rw [h1,dang₁_smul ϑ smooth_b hs hq,dang₁_add ϑ hz hk' hq,
    dang₁_smul ϑ (.const (-1:ℝ)) hk hq,Patch.dot_const,dang_kappa ϑ hq] at h2
  rw [sub_eq_iff_eq_add.mp h2.symm]
  change P.bdot ϑ q • _ + _ + _ = _
  module

end Curvature.Optical.AngularGeometry.LocalOptics
