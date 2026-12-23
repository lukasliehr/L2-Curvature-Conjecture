import Curvature.Optical.MassiveShear.ScreenCurvature
import Curvature.Optical.MassiveShear.ShearRow

/-!
# The Codazzi row of the shear on the closed slab

For `st:fd116-2:angular-equations`. The Ricci identity for `L` in two screen directions gives the
Codazzi equation of the null form at every point, including the caps. In a vacuum its contraction
is `div χ̂ = ½d_Pτ - β + 𝒬` with `𝒬 = ½τκ - χ̂·κ`.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry
open Bel.Null (Index)
open Chart (Form)

section Local

open LocalOptics

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {P : LocalOptics V Θ} {q : V × Θ}
    (hq : q ∈ P.R)
include hq

/-- `g(∇_X Z̃,L) = -χ(X,Z)` for the projection `Z̃` of a constant screen vector `Z`. -/
private theorem pair_along {X Z : V} (hX : P.proj q X = X) (hZ : P.proj q Z = Z) :
    P.g q.1 (P.cov (fun w => P.proj w Z) q X) (P.L q) = -(P.jet q).chi X Z := by
  have h := LocalMetric.compatible (P := P.toLocalMetric) (smooth_proj.at Z) smooth_L hq X
  have h0 : P.D (fun w => P.g w.1 (P.proj w Z) (P.L w)) q = 0 := by
    refine (Patch.D_congr (f' := fun _ => (0:ℝ)) (fun w hw => ?_) hq).trans (Patch.D_const _ _)
    have h := (laws hw).pair_L Z
    rwa [jet_L] at h
  change P.D (fun w => P.g w.1 (P.proj w Z) (P.L w)) q X = _ at h
  rw [h0,zero_apply] at h
  change 0 = P.g q.1 (P.cov (fun w => P.proj w Z) q X) (P.L q) +
    P.g q.1 (P.proj q Z) (P.cov P.L q X) at h
  have h₁ := along_pair hq X hZ
  have h₂ : P.g q.1 X (P.L q) = 0 := by
    have h := (laws hq).pair_L X
    rw [jet_L] at h
    exact (congrArg (fun Y => P.g q.1 Y (P.L q)) hX).symm.trans h
  rw [h₂,zero_mul,sub_zero] at h₁
  rw [hZ,P.symm _ hq.1 Z,h₁] at h
  linarith

/-- The derivative of the null form in a screen direction. -/
private theorem chi_along {X Y Z : V} (hX : P.proj q X = X) (hY : P.proj q Y = Y)
    (hZ : P.proj q Z = Z) : P.toLocalMetric.covT (fun q => two (P.jet q).chi) q X ![Y,Z] =
      P.g q.1 (P.cov (fun w => P.cov P.L w (P.proj w Y)) q X) Z -
        (P.jet q).chi (P.cov (fun w => P.proj w Y) q X) Z +
          (P.jet q).kappa Y * (P.jet q).chi X Z := by
  have sY : P.Smooth (fun w => P.proj w Y) := smooth_proj.at Y
  have sZ : P.Smooth (fun w => P.proj w Z) := smooth_proj.at Z
  have hc := P.toLocalMetric.smooth_cov smooth_L
  set V₁ := P.cov (fun w => P.proj w Y) q X with hV₁
  set V₂ := P.cov (fun w => P.proj w Z) q X with hV₂
  have he := eval_two smooth_chi sY sZ hq X
  have hr : P.D (fun w => (P.jet w).chi (P.proj w Y) (P.proj w Z)) q X =
      P.D (fun w => P.g w.1 (P.cov P.L w (P.proj w Y)) (P.proj w Z)) q X :=
    congrArg (fun B : V →L[ℝ] ℝ => B X) (Patch.D_congr (fun w hw =>
      (((laws hw).chi_proj_left _ _).trans ((laws hw).chi_proj_right _ _))) hq)
  have hm := LocalMetric.compatible (P := P.toLocalMetric) (hc.apply sY) sZ hq X
  rw [hr] at he
  change P.D (fun w => P.g w.1 (P.cov P.L w (P.proj w Y)) (P.proj w Z)) q X = _ at hm
  rw [he] at hm
  simp only [hY,hZ] at hm
  change P.toLocalMetric.covT (fun q => two (P.jet q).chi) q X ![Y,Z] +
    (P.jet q).chi V₁ Z + (P.jet q).chi Y V₂ =
      P.g q.1 (P.cov (fun w => P.cov P.L w (P.proj w Y)) q X) Z +
        P.g q.1 (P.cov P.L q Y) V₂ at hm
  have h₁ := along_screen hq hY V₂
  have h₂ := pair_along hq hX hZ
  rw [P.symm _ hq.1] at h₂
  rw [h₁,h₂] at hm
  linarith

private theorem chi_covT {X : V} (Y Z : V) : P.DP₂ (fun q => (P.jet q).chi) q X Y Z =
    P.toLocalMetric.covT (fun q => two (P.jet q).chi) q X ![P.proj q Y,P.proj q Z] := by
  rw [DP₂,untwo_apply,DP_eq screen_chi hq,pull_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The derivative of the null form is symmetric. -/
theorem local_chi_symm (X Y Z : V) : P.DP₂ (fun q => (P.jet q).chi) q X Y Z =
    P.DP₂ (fun q => (P.jet q).chi) q X Z Y := by
  have h (Y Z : V) := eval_two (P := P) smooth_chi (.const Y) (.const Z) hq X
  have hs (Y Z : V) : (P.jet q).chi Y Z = (P.jet q).chi Z Y := (laws hq).chi_symm Y Z
  have hd (Y Z : V) : P.D (fun q => (P.jet q).chi Y Z) q X = P.D (fun q => (P.jet q).chi Z Y) q X :=
    congrArg (fun B : V →L[ℝ] ℝ => B X) (Patch.D_congr (fun w hw => (laws hw).chi_symm Y Z) hq)
  rw [chi_covT hq,chi_covT hq]
  have h₁ := h (P.proj q Y) (P.proj q Z)
  have h₂ := h (P.proj q Z) (P.proj q Y)
  rw [hd] at h₁
  rw [h₁,hs _ (P.proj q Z),hs (P.proj q Y)] at h₂
  linarith

/-- The Codazzi equation of the null form in a product chart. -/
theorem local_codazzi {X Y Z : V} (hX : P.proj q X = X) (hY : P.proj q Y = Y)
    (hZ : P.proj q Z = Z) : P.DP₂ (fun q => (P.jet q).chi) q X Y Z -
      P.DP₂ (fun q => (P.jet q).chi) q Y X Z = P.four q.1 X Y Z (P.L q) +
        (P.jet q).kappa Y * (P.jet q).chi X Z - (P.jet q).kappa X * (P.jet q).chi Y Z := by
  have hL := laws hq
  rw [chi_covT hq,chi_covT hq,hX,hY,hZ]
  have hi := LocalMetric.ricci_identity (P := P.toLocalMetric) smooth_L (smooth_proj.at X)
    (smooth_proj.at Y) hq
  set V₁ := P.cov (fun w => P.proj w Y) q X with hV₁
  set V₂ := P.cov (fun w => P.proj w X) q Y with hV₂
  have hi' : P.cov (fun w => P.cov P.L w (P.proj w Y)) q X -
      P.cov (fun w => P.cov P.L w (P.proj w X)) q Y - P.cov P.L q (V₁ - V₂) =
        P.Rop q.1 X Y (P.L q) := by
    have h := hi
    simp only [hX,hY] at h
    exact h
  have h₁ := along_pair hq (V₁ - V₂) hZ
  have h₂ : P.g q.1 (V₁ - V₂) (P.L q) = 0 := by
    rw [map_sub,sub_apply,pair_along hq hX hY,pair_along hq hY hX,
      show (P.jet q).chi X Y = _ from hL.chi_symm X Y,sub_self]
  have h₃ := congrArg (fun W => P.g q.1 W Z) hi'
  have h₄ : P.g q.1 (P.Rop q.1 X Y (P.L q)) Z = P.four q.1 X Y Z (P.L q) := rfl
  simp only [map_sub,sub_apply] at h₃
  rw [h₂,zero_mul,sub_zero,map_sub,map_sub,sub_apply,map_sub,sub_apply] at h₁
  rw [chi_along hq hX hY hZ,chi_along hq hY hX hZ,← h₄,← h₃,← hV₁,← hV₂]
  linarith

end Local

section Slab

open NormalSlab PositivePhase
open PhaseSlab (chiHat tau)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O}
    {p : ℝ × M} {θ : A} (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem complete_model : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] complete_model

include hp hθ

theorem chi_symm (X Y Z : ℝ × E) : P.DP₂ θ (fun p => (P.jet p θ).chi) p X Y Z =
    P.DP₂ θ (fun p => (P.jet p θ).chi) p X Z Y := by
  rw [DP₂_at (comp_chi (P := P) (chart_mem_maximalAtlas θ) (preferred_angle hθ)) hp hθ]
  exact local_chi_symm (mem_point hp hθ) X Y Z

/-- The Codazzi equation `(D_Xχ)(Y,Z) - (D_Yχ)(X,Z) = R(X,Y,Z,L) + κ(Y)χ(X,Z) - κ(X)χ(Y,Z)` on the
screen, at every point of the slab. -/
theorem codazzi_chi {X Y Z : ℝ × E} (hX : P.proj p θ X = X) (hY : P.proj p θ Y = Y)
    (hZ : P.proj p θ Z = Z) : P.DP₂ θ (fun p => (P.jet p θ).chi) p X Y Z -
      P.DP₂ θ (fun p => (P.jet p θ).chi) p Y X Z = D.four p X Y Z (P.L p θ) +
        (P.jet p θ).kappa Y * (P.jet p θ).chi X Z -
          (P.jet p θ).kappa X * (P.jet p θ).chi Y Z := by
  have h₀ (X Y Z U : ℝ × E) :
      D.four p X Y Z U = (P.optical p θ).four (P.point p θ).1 X Y Z U := by
    rw [NormalSlab.four,metric_at (P := P) hp hθ]
    rfl
  have h₁ := comp_chi (P := P) (chart_mem_maximalAtlas θ) (preferred_angle hθ)
  rw [proj_at hp hθ] at hX hY hZ
  rw [DP₂_at h₁ hp hθ,DP₂_at h₁ hp hθ,h₀,L_at hp hθ,jet_at hp hθ]
  exact local_codazzi (mem_point (P := P) hp hθ) hX hY hZ

/-- The derivative of the trace of a screen tensor is the trace of its projected derivative. -/
theorem trace_along {F : ℝ × M → A → (ℝ × E) [×2]→L[ℝ] ℝ} (hF : P.ScreenField F) (X : ℝ × E) :
    NormalSlab.diff J (fun q => D.contract q 0 0 (F q θ) ![]) p X =
      D.contract p 0 0 (P.DP θ (fun q => F q θ) p X) ![] := by
  have hc : P.ScreenField fun q θ => D.contract q 0 0 (F q θ) := hF.contract 0 0
  have h := screen_tensor hc hθ
  have h₀ : (fun q => AngularGeometry.pull (P.proj q θ) (D.contract q 0 0 (F q θ))) =
      fun q => D.contract q 0 0 (F q θ) := by
    funext q
    ext m
    exact congrArg (D.contract q 0 0 (F q θ)) (Subsingleton.elim _ _)
  rw [← DP_contract hp hθ hF 0 0 X]
  have h₁ := NormalSlab.eval_rule (D := D) (Y := fun i : Fin 0 => i.elim0) h.1 (fun i => i.elim0)
    hp X
  rw [Finset.univ_eq_empty,Finset.sum_empty,add_zero] at h₁
  have h₂ : P.DP θ (fun q => D.contract q 0 0 (F q θ)) p X ![] =
      D.covT p (fun q => D.contract q 0 0 (F q θ)) X ![] := by
    rw [PositivePhase.DP,h₀]
    exact congrArg (D.covT p _ X) (Subsingleton.elim _ _)
  rw [h₂]
  refine Eq.trans ?_ (h₁.trans (congrArg (D.covT p _ X) (Subsingleton.elim _ _)))
  exact congrArg (fun f => NormalSlab.diff J f p X) (funext fun q =>
    congrArg (D.contract q 0 0 (F q θ)) (Subsingleton.elim _ _))

/-- The trace of the derivative of the null form is the derivative of the expansion. -/
theorem trace_chi {e : Index → ℝ × E} (h : P.ScreenPair p θ e) {X : ℝ × E}
    (hX : P.proj p θ X = X) : ∑ b, P.DP₂ θ (fun p => (P.jet p θ).chi) p X (e b) (e b) =
      P.gradP θ (fun q => tau P q θ) p X := by
  have h₀ (q : ℝ × M) : D.contract q 0 0 (two (P.jet q θ).chi) ![] = tau P q θ := by
    have h₀ : pairForm (two (P.jet q θ).chi) 0 0 ![] = (P.jet q θ).chi :=
      ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Y => rfl
    rw [NormalSlab.contract,contr_apply,h₀]
    rfl
  have h₁ := trace_along hp hθ (chi_screen P) X
  simp only [h₀] at h₁
  rw [PositivePhase.gradP,ContinuousLinearMap.comp_apply,hX,h₁,
    contract_pair hp hθ h (DP_pull hp hθ _ X)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [DP₂,untwo_apply]
  refine congrArg _ (funext fun i => ?_)
  fin_cases i <;> rfl

/-- Screen covectors are determined by their values on an orthonormal pair. -/
theorem covector_ext {e : Index → ℝ × E} (h : P.ScreenPair p θ e) {U W : (ℝ × E) →L[ℝ] ℝ}
    (hU : ∀ X, U (P.proj p θ X) = U X) (hW : ∀ X, W (P.proj p θ X) = W X)
    (he : ∀ c, U (e c) = W (e c)) : U = W :=
  ContinuousLinearMap.ext fun X => by
    rw [← hU X,← hW X]
    exact pair_ext hp hθ h he ((P.laws hp hθ).proj_proj X)

omit hp hθ in
/-- The one-form `𝒬 = ½τκ - χ̂·κ`. -/
def quad (P : PositivePhase D G O) (p : ℝ × M) (θ : A) : (ℝ × E) →L[ℝ] ℝ :=
  (tau P p θ / 2) • (P.jet p θ).kappa - D.mulV p (chiHat P p θ) (P.jet p θ).kappa

theorem chiHat_proj (X Y : ℝ × E) : chiHat P p θ (P.proj p θ X) Y = chiHat P p θ X Y := by
  have hL := P.laws hp hθ
  have h₁ : (P.jet p θ).chi (P.proj p θ X) Y = (P.jet p θ).chi X Y := hL.chi_proj_left X Y
  have h₂ : (P.jet p θ).gamma (P.proj p θ X) Y = (P.jet p θ).gamma X Y := by
    rw [Jet.gamma_apply,Jet.gamma_apply]
    exact congrArg (fun Z => (P.jet p θ).g Z _) (hL.proj_proj X)
  simp only [chiHat,sub_apply,smul_apply,h₁,h₂]

theorem quad_proj (X : ℝ × E) : quad P p θ (P.proj p θ X) = quad P p θ X := by
  have h₁ : (P.jet p θ).kappa (P.proj p θ X) = (P.jet p θ).kappa X :=
    (P.laws hp hθ).kappa_proj X
  have h₂ : D.mulV p (chiHat P p θ) (P.jet p θ).kappa (P.proj p θ X) =
      D.mulV p (chiHat P p θ) (P.jet p θ).kappa X := by
    rw [NormalSlab.mulV,ContinuousLinearMap.flip_apply,ContinuousLinearMap.flip_apply]
    exact chiHat_proj hp hθ X (D.sharp p (P.jet p θ).kappa)
  rw [quad,sub_apply,sub_apply,smul_apply,smul_apply,h₁,h₂]

/-- The contraction of the curvature with the outgoing vector in a vacuum. -/
theorem curvature_trace (hv : D.Vacuum) {e : Index → ℝ × E} (h : P.ScreenPair p θ e) (c : Index) :
    ∑ b, D.four p (e b) (e c) (e b) (P.L p θ) = -P.beta p θ (e c) := by
  have h₁ (b : Index) : D.four p (e b) (e c) (e b) (P.L p θ) =
      -(P.beta p θ (e c) - (if b = c then P.beta p θ (e b) else 0)) := by
    rw [swap_last (P := P) hp hθ,pair_first (P := P) hp hθ,
      curvature_L hp hθ (h.fix hp hθ b) (h.fix hp hθ b) (h.fix hp hθ c) hv,h.pair,h.pair,
      if_pos rfl]
    split_ifs <;> ring
  simp only [h₁]
  rw [Finset.sum_neg_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_ite_eq',
    if_pos (Finset.mem_univ c),Finset.card_univ,Fintype.card_fin,two_smul,add_sub_cancel_right]

/-- The derivative of the shear in a frame. -/
theorem shear_entry {e : Index → ℝ × E} (h : P.ScreenPair p θ e) {X : ℝ × E}
    (hX : P.proj p θ X = X) (a c : Index) :
    P.DP θ (fun q => two (chiHat P q θ)) p X ![e a,e c] =
      P.DP₂ θ (fun p => (P.jet p θ).chi) p X (e a) (e c) -
        if a = c then P.gradP θ (fun q => tau P q θ) p X / 2 else 0 := by
  have h₀ : P.DP θ (fun q => two (chiHat P q θ)) p X =
      (P.jet p θ).stf (P.DP θ (fun q => two (P.jet q θ).chi) p X) := by
    rw [← DP_stf hp hθ (chi_screen P) X]
    exact DP_congr hp (fun q hq => chiHat_stf P hq hθ) _
  have hs := chi_symm (P := P) hp hθ X (e c) (e a)
  have ht := trace_chi hp hθ h hX
  simp only [DP₂,untwo_apply] at hs ht ⊢
  rw [h₀,stf_pair hp hθ h (DP_pull hp hθ _ X),hs,ht]
  split_ifs <;> ring

/-- `div χ̂ = ½d_Pτ - β + 𝒬` at every point of a vacuum slab. -/
theorem div_shear (hv : D.Vacuum) :
    D.contract p 0 0 (P.nabla θ (fun q => two (chiHat P q θ)) p) =
      one ((2⁻¹ : ℝ) • P.gradP θ (fun q => tau P q θ) p - P.beta p θ + quad P p θ) := by
  obtain ⟨e,h,-,hf⟩ := exists_pair (P := P) hp hθ
  have hL := P.laws hp hθ
  have hn := (chiHat_screen P).nabla
  have hS := hn.screen p hp θ hθ
  have hk (X : ℝ × E) : (P.jet p θ).kappa (P.proj p θ X) = (P.jet p θ).kappa X := hL.kappa_proj X
  have ht := PhaseSlab.ScreenFrame.tau hp hθ (P := P) (e := e)
    ⟨fun b => (PhaseSlab.mem_iff_proj P hp hθ).mpr (hf b),h.pair⟩
  have hq (X : ℝ × E) (hX : P.proj p θ X = X) : quad P p θ X = tau P p θ * (P.jet p θ).kappa X -
      ∑ b, (P.jet p θ).chi X (e b) * (P.jet p θ).kappa (e b) := by
    have h₁ (b : Index) : (P.jet p θ).gamma X (e b) = D.metric p X (e b) := by
      rw [Jet.gamma_apply]
      exact congrArg₂ (fun X Y => D.metric p X Y) hX (hf b)
    have h₂ : ∑ b, D.metric p X (e b) * (P.jet p θ).kappa (e b) = (P.jet p θ).kappa X := by
      conv_rhs => rw [← hk X,h.proj hp hθ X,map_sum]
      simp only [map_smul,smul_eq_mul]
    rw [quad,sub_apply,mulV_frame hp hθ (h.proj hp hθ) hk]
    simp only [chiHat,sub_apply,smul_apply,h₁,smul_eq_mul,sub_mul,mul_assoc,
      Finset.sum_sub_distrib,← Finset.mul_sum,h₂]
    ring
  have hc (c : Index) : D.contract p 0 0 (P.nabla θ (fun q => two (chiHat P q θ)) p) ![e c] =
      P.gradP θ (fun q => tau P q θ) p (e c) / 2 - P.beta p θ (e c) + quad P p θ (e c) := by
    have h₁ (b : Index) := codazzi_chi hp hθ (hf b) (hf c) (hf b)
    have h₂ := curvature_trace hp hθ hv h c
    have h₃ := trace_chi hp hθ h (hf c)
    rw [contract_pair hp hθ h hS]
    have h₄ (b : Index) : P.nabla θ (fun q => two (chiHat P q θ)) p
        (Fin.cons (e b) (Fin.cons (e b) ![e c] : Fin 2 → ℝ × E) : Fin 3 → ℝ × E) =
          P.DP θ (fun q => two (chiHat P q θ)) p (e b) ![e b,e c] := by
      rw [PositivePhase.nabla_apply]
      exact congrArg₂ (fun X m => P.DP θ (fun q => two (chiHat P q θ)) p X m) (hf b) rfl
    have h₅ (b : Index) : P.DP₂ θ (fun p => (P.jet p θ).chi) p (e b) (e b) (e c) =
        D.four p (e b) (e c) (e b) (P.L p θ) +
          (P.jet p θ).kappa (e c) * (P.jet p θ).chi (e b) (e b) -
          (P.jet p θ).chi (e c) (e b) * (P.jet p θ).kappa (e b) +
            P.DP₂ θ (fun p => (P.jet p θ).chi) p (e c) (e b) (e b) := by
      rw [chi_symm hp hθ (e b) (e b) (e c)]
      linarith [h₁ b]
    have h₆ (b : Index) := shear_entry hp hθ h (hf b) b c
    have h₇ : ∑ b, (if b = c then P.gradP θ (fun q => tau P q θ) p (e b) / 2 else 0) =
        P.gradP θ (fun q => tau P q θ) p (e c) / 2 := by
      rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ c)]
    rw [Finset.sum_congr rfl fun b _ => ((h₄ b).trans (h₆ b)).trans
      (congrArg (· - _) (h₅ b)),Finset.sum_sub_distrib,h₇,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,Finset.sum_add_distrib,h₂,h₃,← Finset.mul_sum,← ht,hq _ (hf c)]
    ring
  have hU : unone (D.contract p 0 0 (P.nabla θ (fun q => two (chiHat P q θ)) p)) =
      (2⁻¹ : ℝ) • P.gradP θ (fun q => tau P q θ) p - P.beta p θ + quad P p θ := by
    refine covector_ext hp hθ h (fun X => ?_) (fun X => ?_) fun c => ?_
    · have h₁ := DFunLike.congr_fun ((hn.contract 0 0).screen p hp θ hθ) ![X]
      rw [pull_apply] at h₁
      rw [unone_apply,unone_apply,← h₁]
      exact congrArg _ (funext fun i => by fin_cases i; rfl)
    · have hh : P.proj p θ (P.proj p θ X) = P.proj p θ X := hL.proj_proj X
      have h₁ : P.beta p θ (P.proj p θ X) = P.beta p θ X := by
        rw [PositivePhase.beta_apply,PositivePhase.beta_apply,hh]
      have h₂ : P.gradP θ (fun q => tau P q θ) p (P.proj p θ X) =
          P.gradP θ (fun q => tau P q θ) p X := by
        rw [PositivePhase.gradP,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hh]
      rw [add_apply,add_apply,sub_apply,sub_apply,smul_apply,smul_apply,h₁,h₂,quad_proj hp hθ]
    · rw [unone_apply,hc c,add_apply,sub_apply,smul_apply,smul_eq_mul]
      ring
  rw [← hU,one_unone]

end Slab

end Curvature.Optical.MassiveShear
