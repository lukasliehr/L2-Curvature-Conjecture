import Curvature.Optical.AngularGeometry.Jet

/-!
# The normal part of the derivative of a screen vector

For `st:a19-massive-shear:commutators`, pointwise. On the screen `C_X = (1-Π)𝐃_X` is
`C_X Y = g(Y,𝐃_X T)T - g(Y,𝐃_X N)N`, and its Lorentz adjoint is `-Π𝐃_X` on the normal plane. The
optical laws give the rows `C_X = -η(X,·)T - Θ(X,·)N` for a screen vector `X` and
`C_N = -κT - (κ-ζ)N`. The skew endomorphism `J_{X,Y}` combines a screen covector with these maps.
-/

open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.Jet

open Chart (Form Lin)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (j : Jet V)

/-- The derivative of the spatial normal. -/
def DN : V →L[ℝ] V := j.DL - j.DT

/-- The normal part `C_X` of the derivative along `X` on the screen, extended by projection. -/
def nor (X : V) : V →L[ℝ] V :=
  ((j.g (j.DT X)).comp j.proj).smulRight j.T - ((j.g (j.DN X)).comp j.proj).smulRight j.N

/-- The Lorentz adjoint `C_X^*` of `C_X`, a map from the normal plane to the screen. -/
def adj (X : V) : V →L[ℝ] V :=
  (j.g j.T).smulRight (j.proj (j.DT X)) - (j.g j.N).smulRight (j.proj (j.DN X))

/-- The endomorphism `J_{X,Y}` of the screen for a covector `r`, with the entries
`g(Z,JW) = r(W)g(Z,Y) - r(Z)g(Y,W) + g(Z,(C_X^*C_Y - C_Y^*C_X)W)`. -/
def skew (r : V →L[ℝ] ℝ) (X Y : V) : V →L[ℝ] V :=
  (r.comp j.proj).smulRight (j.proj Y) - ((j.g (j.proj Y)).comp j.proj).smulRight
    (j.sharp (r.comp j.proj)) + ((j.adj X).comp (j.nor Y) - (j.adj Y).comp (j.nor X))

theorem DN_apply (X : V) : j.DN X = j.DL X - j.DT X := rfl

theorem nor_apply (X Y : V) : j.nor X Y =
    j.g (j.DT X) (j.proj Y) • j.T - j.g (j.DN X) (j.proj Y) • j.N := rfl

theorem adj_apply (X H : V) : j.adj X H =
    j.g j.T H • j.proj (j.DT X) - j.g j.N H • j.proj (j.DN X) := rfl

theorem skew_apply (r : V →L[ℝ] ℝ) (X Y W : V) : j.skew r X Y W =
    r (j.proj W) • j.proj Y - j.g (j.proj Y) (j.proj W) • j.sharp (r.comp j.proj) +
      (j.adj X (j.nor Y W) - j.adj Y (j.nor X W)) := rfl

theorem nor_smul (c : ℝ) (X : V) : j.nor (c • X) = c • j.nor X := by
  ext Y
  change j.nor (c • X) Y = c • j.nor X Y
  simp only [nor_apply,map_smul,smul_apply,smul_eq_mul]
  module

theorem adj_smul (c : ℝ) (X : V) : j.adj (c • X) = c • j.adj X := by
  ext Y
  change j.adj (c • X) Y = c • j.adj X Y
  simp only [adj_apply,map_smul]
  module

namespace Laws

variable {j} (h : j.Laws)
include h

/-- `C_X^*` is the adjoint of `C_X` for the Lorentz metric. -/
theorem adjoint (X Y H : V) : j.g Y (j.adj X H) = j.g (j.nor X Y) H := by
  rw [adj_apply,nor_apply]
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
  rw [← h.proj_symm Y,← h.proj_symm Y,h.symm (j.proj Y),h.symm (j.proj Y)]
  ring

theorem proj_nor (X Y : V) : j.proj (j.nor X Y) = 0 := by
  rw [nor_apply,map_sub,map_smul,map_smul,h.proj_T,h.proj_N,smul_zero,smul_zero,sub_zero]

theorem nor_proj (X Y : V) : j.nor X (j.proj Y) = j.nor X Y := by
  rw [nor_apply,nor_apply,h.proj_proj]

/-- `C_X^*H` is the screen part of `-𝐃_X H` for a normal vector. -/
theorem adj_combination (X : V) (a c : ℝ) :
    j.adj X (a • j.T + c • j.N) = -j.proj (a • j.DT X + c • j.DN X) := by
  rw [adj_apply]
  simp only [map_add,map_smul,h.TT,h.TN,h.NT,h.NN,smul_eq_mul]
  module

omit h in
theorem normal_split {H : V} (hH : j.proj H = 0) : H = -j.g H j.T • j.T + j.g H j.N • j.N := by
  have hs := split (j := j) H
  rw [hH] at hs
  exact hs.trans (by module)

theorem sharp_smul (c : ℝ) (a : V →L[ℝ] ℝ) : j.sharp (c • a) = c • j.sharp a := by
  refine h.ext fun Z => ?_
  rw [h.sharp_pair,map_smul]
  exact congrArg (c • ·) (h.sharp_pair a Z).symm

theorem theta_symm (X Y : V) : j.theta X Y = j.theta Y X := by
  change j.chi X Y + j.eta X Y = j.chi Y X + j.eta Y X
  rw [h.chi_symm,h.eta_symm]

theorem theta_proj_left (X Y : V) : j.theta (j.proj X) Y = j.theta X Y := by
  change j.chi _ Y + j.eta _ Y = j.chi X Y + j.eta X Y
  rw [h.chi_proj_left,h.eta_proj_left]

theorem theta_proj_right (X Y : V) : j.theta X (j.proj Y) = j.theta X Y := by
  change j.chi X _ + j.eta X _ = j.chi X Y + j.eta X Y
  rw [h.chi_proj_right,h.eta_proj_right]

/-- `𝐃_X T = -η(X,·)♯ - κ(X)N` for a screen vector. -/
theorem DT_screen (X : V) : j.DT (j.proj X) = -j.sharp (j.eta X) - j.kappa X • j.N := by
  have hs (Z : V) : j.g (j.sharp (j.eta X)) (j.proj Z) = j.eta X Z := by
    rw [h.sharp_pair,h.eta_proj_right]
  refine h.ext_screen ?_ ?_ fun Z => ?_
  · rw [h.DT_T,map_sub,map_neg,map_smul,sub_apply,neg_apply,smul_apply,h.sharp_pair,h.NT,
      ← h.eta_proj_right,h.proj_T]
    simp
  · rw [map_sub,map_neg,map_smul,sub_apply,neg_apply,smul_apply,h.sharp_pair,h.NN,
      ← h.eta_proj_right,h.proj_N,← h.k_N,k_apply]
    simp
  · rw [map_sub,map_neg,map_smul,sub_apply,neg_apply,smul_apply,hs,h.N_pair,eta_apply,k_apply]
    simp

/-- `𝐃_X N = Θ(X,·)♯ - κ(X)T` for a screen vector. -/
theorem DN_screen (X : V) : j.DN (j.proj X) = j.sharp (j.theta X) - j.kappa X • j.T := by
  have hs : j.sharp (j.theta X) = j.sharp (j.chi X) + j.sharp (j.eta X) := by
    refine h.ext fun Z => ?_
    rw [map_add,add_apply,h.sharp_pair,h.sharp_pair,h.sharp_pair]
    rfl
  rw [DN_apply,h.horizontal,h.DT_screen,hs,L]
  module

/-- `C_X = -η(X,·)T - Θ(X,·)N` for a screen vector. -/
theorem nor_screen (X Y : V) :
    j.nor (j.proj X) Y = -j.eta X Y • j.T - j.theta X Y • j.N := by
  have hs (a : V →L[ℝ] ℝ) : j.g (j.sharp a) (j.proj Y) = a (j.proj Y) := h.sharp_pair _ _
  rw [nor_apply,h.DT_screen,h.DN_screen]
  simp only [map_sub,map_neg,map_smul,sub_apply,neg_apply,smul_apply,hs,h.N_pair,h.T_pair,
    h.eta_proj_right,h.theta_proj_right,smul_zero,sub_zero]

/-- `C_N = -κT - (κ-ζ)N`. -/
theorem nor_N (Y : V) :
    j.nor j.N Y = -j.kappa Y • j.T - (j.kappa Y - j.zeta Y) • j.N := by
  have hs (a : V →L[ℝ] ℝ) : j.g (j.sharp a) (j.proj Y) = a (j.proj Y) := h.sharp_pair _ _
  have ht : j.g (j.DT j.N) (j.proj Y) = -j.kappa Y := by
    have hN : j.N = j.L - j.T := by simp [L]
    rw [hN,map_sub,h.time_along,map_sub,sub_apply,h.acceleration,map_sub,map_smul,sub_apply,
      smul_apply,hs,h.N_pair,h.T_pair,h.U_proj,U_apply,v_apply]
    simp only [smul_eq_mul,mul_zero]
    ring
  have hn : j.g (j.DN j.N) (j.proj Y) = j.kappa Y - j.zeta Y := by
    rw [DN_apply,map_sub,sub_apply,ht,h.along_N,map_sub,map_smul,sub_apply,smul_apply,hs,h.L_pair,
      h.zeta_proj]
    simp only [smul_eq_mul,mul_zero]
    ring
  rw [nor_apply,ht,hn]

/-- The row of `C_N` in the null frame, `½[(-κ̄-(κ+d_P log n-ζ))L - ζB]`. -/
theorem nor_N_null (Y : V) : j.nor j.N Y =
    (1/2 : ℝ) • ((-j.U Y - (j.kappa Y + j.v Y - j.zeta Y)) • j.L - j.zeta Y • j.B) := by
  rw [h.nor_N,U_apply,L,B]
  module

/-- The entries of `J`, which show that it is skew. -/
theorem pair_skew (r : V →L[ℝ] ℝ) (X Y Z W : V) : j.g Z (j.skew r X Y W) =
    r (j.proj W) * j.g Z (j.proj Y) - r (j.proj Z) * j.g (j.proj Y) W +
      (j.g (j.nor X Z) (j.nor Y W) - j.g (j.nor Y Z) (j.nor X W)) := by
  rw [skew_apply]
  simp only [map_add,map_sub,map_smul,smul_eq_mul]
  rw [h.adjoint,h.adjoint,h.symm Z (j.sharp _),h.sharp_pair,h.proj_pair,
    ContinuousLinearMap.comp_apply]
  ring

theorem skew_symm (r : V →L[ℝ] ℝ) (X Y Z W : V) :
    j.g Z (j.skew r X Y W) = -j.g (j.skew r X Y Z) W := by
  rw [h.symm (j.skew r X Y Z) W,h.pair_skew,h.pair_skew,h.symm (j.proj Y) W,h.symm (j.proj Y) Z,
    h.symm (j.nor X Z),h.symm (j.nor Y Z)]
  ring

theorem skew_proj_mid (r : V →L[ℝ] ℝ) (X Y Z W : V) :
    j.g (j.proj Z) (j.skew r X Y W) = j.g Z (j.skew r X Y W) := by
  rw [h.pair_skew,h.pair_skew,h.nor_proj,h.nor_proj,h.proj_proj,h.proj_pair,h.proj_symm Z]

theorem proj_skew (r : V →L[ℝ] ℝ) (X Y W : V) :
    j.proj (j.skew r X Y W) = j.skew r X Y W := by
  refine h.ext fun Z => ?_
  rw [h.proj_symm,h.symm _ (j.proj Z),h.skew_proj_mid,h.symm Z]

theorem skew_proj (r : V →L[ℝ] ℝ) (X Y W : V) :
    j.skew r X Y (j.proj W) = j.skew r X Y W := by
  rw [skew_apply,skew_apply,h.proj_proj,h.nor_proj,h.nor_proj]

theorem skew_congr (r : V →L[ℝ] ℝ) (X : V) {Y Y' W W' : V} (hY : j.proj Y = j.proj Y')
    (hW : j.proj W = j.proj W') : j.skew r X (j.proj Y) W = j.skew r X (j.proj Y') W' := by
  rw [hY,← h.skew_proj r X _ W,hW,h.skew_proj]

end Laws
end Curvature.Optical.AngularGeometry.Jet
