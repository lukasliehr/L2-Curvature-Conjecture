import Curvature.Optical.AngularGeometry.Variation

/-!
# Spacetime derivatives of the angular normal

`st:first-angular:W-lemma` and `st:first-angular:full-lemma` in a chart. The angular
derivatives of the first frame rows of `L` are computed twice, with the product rule
for the connection and with the variations of the coefficients.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.LocalOptics

open Chart (Form Lin)

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {P : LocalOptics V Θ} {q : V × Θ} (ϑ : Θ)

/-! ### The first rows as vector fields -/

theorem row_L (hq : q ∈ P.R) : P.cov P.L q (P.L q) = -(P.jet q).d • P.L q := by
  have h := (laws hq).generator.1
  rwa [jet_L] at h

theorem row_proj (hq : q ∈ P.R) (X : V) : P.cov P.L q (P.proj q X) =
    P.sharp q ((P.jet q).chi X) - (P.jet q).kappa X • P.L q := by
  have h := (laws hq).horizontal X
  rwa [jet_L] at h

theorem row_N (hq : q ∈ P.R) : P.cov P.L q (P.N q) =
    -(P.jet q).delta • P.L q - P.sharp q (P.jet q).zeta := by
  have h := (laws hq).along_N
  rwa [jet_L] at h

theorem row_B (hq : q ∈ P.R) : P.cov P.L q (P.B q) =
    (P.jet q).nu • P.L q + (2:ℝ) • P.sharp q (P.jet q).zeta := by
  have h := (laws hq).incoming
  rwa [jet_L] at h

theorem row_W (hq : q ∈ P.R) : P.cov P.L q (P.W ϑ q) =
    P.sharp q ((P.jet q).chi (P.W ϑ q)) - (P.jet q).kappa (P.W ϑ q) • P.L q := by
  have h := row_proj hq (P.W ϑ q)
  rwa [proj_W ϑ hq] at h

/-- The normal has derivative `U♯ - dT` along the generator. -/
theorem row_normal (hq : q ∈ P.R) : P.cov P.N q (P.L q) =
    P.sharp q (P.jet q).U - (P.jet q).d • P.T q.1 := by
  have h := (laws hq).normal_along
  rw [jet_L] at h
  have hs := LocalMetric.cov_sub (P := P.toLocalMetric) smooth_L smooth_Tq hq
  exact (congrArg (fun A : V →L[ℝ] V => A (P.L q)) hs).trans h

theorem smooth_sharp {a : V × Θ → V →L[ℝ] ℝ} (ha : P.Smooth a) :
    P.Smooth (fun q => P.sharp q (a q)) :=
  (Patch.Smooth.lift P.toLocalMetric.smooth_inverse).apply ha

private theorem dot_row {X : V × Θ → V} (hX : P.Smooth X) (hq : q ∈ P.R) :
    dot ϑ (fun q => P.cov P.L q (X q)) q =
      P.cov P.L q (dot ϑ X q) + P.cov (P.W ϑ) q (X q) := by
  rw [show P.cov (P.W ϑ) q = P.cov (dot ϑ P.L) q from
    LocalMetric.cov_congr (P := P.toLocalMetric) (fun w hw => (dot_L ϑ hw).symm) hq]
  exact LocalMetric.dot_cov (P := P.toLocalMetric) ϑ smooth_L hX hq

/-! ### Transport of the angular normal -/

/-- `D_L W = -χW - dW - U(W)L`. -/
theorem transport_W (hq : q ∈ P.R) : P.cov (P.W ϑ) q (P.L q) =
    -P.sharp q ((P.jet q).chi (P.W ϑ q)) - (P.jet q).d • P.W ϑ q -
      (P.jet q).U (P.W ϑ q) • P.L q := by
  have h := dot_row ϑ smooth_L hq
  have he : dot ϑ (fun q => P.cov P.L q (P.L q)) q = dot ϑ (fun q => -(P.jet q).d • P.L q) q :=
    Patch.dot_congr ϑ (fun w hw => row_L hw) hq
  rw [he,Patch.dot_smul ϑ smooth_d.neg smooth_L hq,Patch.dot_neg ϑ smooth_d hq,dot_d ϑ hq,
    dot_L ϑ hq,row_W ϑ hq] at h
  rw [← sub_eq_iff_eq_add'.mpr h]
  module

/-- The screen part `D^P_L W = -χW - dW`. -/
theorem transport_W_screen (hq : q ∈ P.R) : P.DV (P.W ϑ) q (P.L q) =
    -P.sharp q ((P.jet q).chi (P.W ϑ q)) - (P.jet q).d • P.W ϑ q := by
  have hs : P.proj q (P.sharp q ((P.jet q).chi (P.W ϑ q))) = P.sharp q ((P.jet q).chi (P.W ϑ q)) :=
    (laws hq).sharp_proj (a := (P.jet q).chi (P.W ϑ q)) fun Z => (laws hq).chi_proj_right _ Z
  rw [DV,transport_W ϑ hq,map_sub,map_sub,map_neg,map_smul,map_smul,proj_L hq,proj_W ϑ hq,hs,
    smul_zero,sub_zero]

/-! ### Section and incoming derivatives -/

/-- For a screen vector `X`,
`D_X W = C(X,·)♯ - κ(X)W - g(X,W)ζ♯ - χ(X,W)N - η(X,W)L`. -/
theorem section_W (hq : q ∈ P.R) {X : V} (hX : P.proj q X = X) : P.cov (P.W ϑ) q X =
    P.sharp q (P.dang₂ ϑ (fun q => (P.jet q).chi) q X) - (P.jet q).kappa X • P.W ϑ q -
      P.g q.1 X (P.W ϑ q) • P.sharp q (P.jet q).zeta - (P.jet q).chi X (P.W ϑ q) • P.N q -
        (P.jet q).eta X (P.W ϑ q) • P.L q := by
  have hL := laws hq
  have h := dot_row ϑ (smooth_proj.at X) hq
  have ha : P.Screen (fun q => one ((P.jet q).chi X)) :=
    screen_one (smooth_chi.at X) fun q hq Y => (laws hq).chi_proj_right X Y
  have he : dot ϑ (fun q => P.cov P.L q (P.proj q X)) q =
      dot ϑ (fun q => P.sharp q ((P.jet q).chi X) - (P.jet q).kappa X • P.L q) q :=
    Patch.dot_congr ϑ (fun w hw => row_proj hw X) hq
  have hd : P.dang₁ ϑ (fun q => (P.jet q).chi X) q = P.dang₂ ϑ (fun q => (P.jet q).chi) q X := by
    ext Y
    rw [dang₁_apply ϑ ha hq,dang₂_apply ϑ screen_chi hq,hX,Patch.dot_at ϑ smooth_chi hq]
  have hN : P.g q.1 (P.N q) X = 0 := by
    rw [← hX]
    exact hL.N_pair X
  have hp : dot ϑ (fun q => P.proj q X) q = -P.g q.1 X (P.W ϑ q) • P.N q := by
    rw [Patch.dot_at ϑ smooth_proj hq]
    conv_lhs => rw [← hX]
    exact dot_proj_screen ϑ hq X
  rw [he,Patch.dot_sub ϑ (smooth_sharp (smooth_chi.at X)) ((smooth_kappa.at X).smul smooth_L) hq,
    Patch.dot_smul ϑ (smooth_kappa.at X) smooth_L hq,dot_L ϑ hq,Patch.dot_at ϑ smooth_kappa hq,
    dot_kappa ϑ hq,dot_sharp ϑ ha hq,hd,hN,hp,hX,map_smul,row_N hq] at h
  rw [← sub_eq_iff_eq_add'.mpr h,show (P.jet q).eta X (P.W ϑ q) = _ from hL.eta_symm X _,
    P.symm _ hq.1 X]
  module

/-- `D_B W = 2Z♯ + χW + νW + (κ+v)(W)L - 2ζ(W)N`. -/
theorem incoming_W (hq : q ∈ P.R) : P.cov (P.W ϑ) q (P.B q) =
    (2:ℝ) • P.sharp q (P.dang₁ ϑ (fun q => (P.jet q).zeta) q) +
      P.sharp q ((P.jet q).chi (P.W ϑ q)) + (P.jet q).nu • P.W ϑ q +
        ((P.jet q).kappa (P.W ϑ q) + (P.jet q).v (P.W ϑ q)) • P.L q -
          (2*(P.jet q).zeta (P.W ϑ q)) • P.N q := by
  have h := dot_row ϑ smooth_B hq
  have he : dot ϑ (fun q => P.cov P.L q (P.B q)) q =
      dot ϑ (fun q => (P.jet q).nu • P.L q + (2:ℝ) • P.sharp q (P.jet q).zeta) q :=
    Patch.dot_congr ϑ (fun w hw => row_B hw) hq
  have hs := smooth_sharp (P := P) smooth_zeta
  rw [he,Patch.dot_add ϑ (smooth_nu.smul smooth_L) ((Patch.Smooth.const (2:ℝ)).smul hs) hq,
    Patch.dot_smul ϑ smooth_nu smooth_L hq,Patch.dot_smul ϑ (.const (2:ℝ)) hs hq,Patch.dot_const,
    dot_nu ϑ hq,dot_L ϑ hq,dot_sharp ϑ screen_zeta hq,dot_B ϑ hq,map_neg,row_W ϑ hq] at h
  rw [← sub_eq_iff_eq_add'.mpr h]
  module

end Curvature.Optical.AngularGeometry.LocalOptics
