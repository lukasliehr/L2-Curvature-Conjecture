import Curvature.Optical.AngularGeometry.ShearBound

/-!
# The equation of the differentiated shear in a screen pair

For Lemma `st:fd115-3:shear-equation`. The transport equation of `C = 𝔡χ` along L is evaluated in
an orthonormal pair of the screen. The torsion equation replaces the curvature component β by
`-𝐃_Lζ - χ·(ζ + κ̄)`, so that no curvature remains.
-/

open Finset Manifold IsManifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.AngularGeometry.PositivePhase

open Bel.Null (Index axis)
open Chart (Form)
open NormalSlab

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A]
    {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O} {p : ℝ × M} {θ : A}

namespace ScreenPair

variable (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) {e : Index → ℝ × E} (h : P.ScreenPair p θ e)
include hp hθ h

/-- The composition of two forms in a screen pair. -/
theorem mul_frame {S C : Form (ℝ × E)} (hC : ∀ X Y, C (P.proj p θ X) Y = C X Y) (a c : Index) :
    D.mul p S C (e a) (e c) = ∑ x, S (e a) (e x) * C (e x) (e c) := by
  change C (D.sharp p (S (e a))) (e c) = _
  have hs (X : ℝ × E) : D.metric p (D.sharp p (S (e a))) X = S (e a) X :=
    (P.laws hp hθ).sharp_pair _ X
  rw [← hC,h.proj hp hθ]
  simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,smul_eq_mul,hs]

/-- The contraction of a form with a covector in a screen pair. -/
theorem mulV_frame {S : Form (ℝ × E)} (hS : ∀ X Y, S X (P.proj p θ Y) = S X Y)
    (a : (ℝ × E) →L[ℝ] ℝ) (x : Index) :
    D.mulV p S a (e x) = ∑ c, S (e x) (e c) * a (e c) := by
  change S (e x) (D.sharp p a) = _
  have hs (X : ℝ × E) : D.metric p (D.sharp p a) X = a X := (P.laws hp hθ).sharp_pair _ X
  rw [← hS,h.proj hp hθ]
  simp only [map_sum,map_smul,smul_eq_mul,hs]
  exact sum_congr rfl fun d _ => mul_comm _ _

/-- A covector on a screen vector. -/
theorem value_frame {X : ℝ × E} (hX : P.proj p θ X = X) (a : (ℝ × E) →L[ℝ] ℝ) :
    a X = ∑ c, a (e c) * D.metric p X (e c) := by
  conv_lhs => rw [h.expand hp hθ hX]
  simp only [map_sum,map_smul,smul_eq_mul]
  exact sum_congr rfl fun d _ => mul_comm _ _

/-- The derivative in a screen direction in terms of the section derivative. -/
theorem nabla_frame {r : ℕ} {X : ℝ × E} (hX : P.proj p θ X = X)
    (F : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) (m : Fin r → ℝ × E) :
    P.DP θ F p X m = ∑ c, D.metric p X (e c) * P.nabla θ F p (Matrix.vecCons (e c) m) := by
  have hd (Y : ℝ × E) : P.DP θ F p Y = ((pullL (P.proj p θ)).comp
      (D.covT p fun p' => pull (P.proj p' θ) (F p'))) Y := rfl
  conv_lhs => rw [h.expand hp hθ hX,hd,map_sum,_root_.sum_apply]
  refine sum_congr rfl fun c _ => ?_
  change _ = D.metric p X (e c) * P.nabla θ F p (Fin.cons (e c) m)
  rw [map_smul,nabla_apply,Fin.cons_zero,Fin.tail_cons,h.fix hp hθ]
  rfl

theorem gamma_frame (a c : Index) :
    (P.jet p θ).gamma (e a) (e c) = if a = c then 1 else 0 := by
  rw [(P.laws hp hθ).gamma_eq]
  have h₁ : (P.jet p θ).proj (e a) = e a := h.fix hp hθ a
  rw [h₁]
  exact h.pair a c

variable (ϑ : TangentSpace 𝓘(ℝ,G) θ)

theorem act_frame (S : Form (ℝ × E)) (a c : Index) : P.act₂ p θ ϑ S (e a) (e c) =
    ∑ x, (D.metric p (P.W p θ ϑ) (e a) * (P.jet p θ).U (e x) -
        (P.jet p θ).U (e a) * D.metric p (P.W p θ ϑ) (e x)) * S (e x) (e c) +
      ∑ x, (D.metric p (P.W p θ ϑ) (e c) * (P.jet p θ).U (e x) -
        (P.jet p θ).U (e c) * D.metric p (P.W p θ ϑ) (e x)) * S (e a) (e x) := by
  have hW := W_screen (P := P) hp hθ ϑ
  have hU (X : ℝ × E) : (P.jet p θ).U (P.proj p θ X) = (P.jet p θ).U X := (P.laws hp hθ).U_proj X
  have h₁ := action_frame (e := e) (h.sharp hp hθ hU) (h.expand hp hθ hW) (two S) ![e a,e c]
  refine h₁.trans ?_
  rw [Fin.sum_univ_two]
  rfl

theorem curvature_frame (a c : Index) : P.curvAlpha p θ ϑ (e a) (e c) =
    2 * (D.metric p (P.W p θ ϑ) (e a) * P.beta p θ (e c) +
      P.beta p θ (e a) * D.metric p (P.W p θ ϑ) (e c) -
        if a = c then ∑ x, P.beta p θ (e x) * D.metric p (P.W p θ ϑ) (e x) else 0) := by
  change 2 * (D.metric p (P.W p θ ϑ) (e a) * P.beta p θ (e c) +
    P.beta p θ (e a) * D.metric p (P.W p θ ϑ) (e c) -
      P.beta p θ (P.W p θ ϑ) * (P.jet p θ).gamma (e a) (e c)) = _
  rw [h.gamma_frame hp hθ,h.value_frame hp hθ (W_screen (P := P) hp hθ ϑ) (P.beta p θ),mul_ite,
    mul_one,mul_zero]

/-- The transport equation of `C = 𝔡χ` in a screen pair, without curvature components. -/
theorem dchi_equation (hv : D.Vacuum) (a c : Index) :
    P.DP θ (fun p => two (P.dchi p θ ϑ)) p (P.L p θ) ![e a,e c] =
      -(∑ x, D.metric p (P.W p θ ϑ) (e x) *
        P.nabla θ (fun p => two (P.jet p θ).chi) p ![e x,e a,e c]) -
      ∑ x, P.dchi p θ ϑ (e a) (e x) * (P.jet p θ).chi (e x) (e c) -
      ∑ x, (P.jet p θ).chi (e a) (e x) * P.dchi p θ ϑ (e x) (e c) -
      (P.jet p θ).d * P.dchi p θ ϑ (e a) (e c) -
      (∑ x, (P.jet p θ).kappa (e x) * D.metric p (P.W p θ ϑ) (e x) +
        ∑ x, (P.jet p θ).U (e x) * D.metric p (P.W p θ ϑ) (e x)) * (P.jet p θ).chi (e a) (e c) -
      (∑ x, (D.metric p (P.W p θ ϑ) (e a) * (P.jet p θ).U (e x) -
          (P.jet p θ).U (e a) * D.metric p (P.W p θ ϑ) (e x)) * (P.jet p θ).chi (e x) (e c) +
        ∑ x, (D.metric p (P.W p θ ϑ) (e c) * (P.jet p θ).U (e x) -
          (P.jet p θ).U (e c) * D.metric p (P.W p θ ϑ) (e x)) * (P.jet p θ).chi (e a) (e x)) -
      2 * (D.metric p (P.W p θ ϑ) (e a) * P.beta p θ (e c) +
        P.beta p θ (e a) * D.metric p (P.W p θ ϑ) (e c) -
          if a = c then ∑ x, P.beta p θ (e x) * D.metric p (P.W p θ ϑ) (e x) else 0) := by
  have hL := P.laws hp hθ
  have hW := W_screen (P := P) hp hθ ϑ
  have h₀ := DFunLike.congr_fun (DFunLike.congr_fun (transport_dchi (P := P) hp hθ ϑ hv)
    (e a)) (e c)
  have h₁ := (untwo_apply (P.DP θ (fun p => two (P.jet p θ).chi) p (P.W p θ ϑ)) (e a) (e c)).trans
    (h.nabla_frame hp hθ hW (fun p => two (P.jet p θ).chi) ![e a,e c])
  have h₂ := untwo_apply (P.DP θ (fun p => two (P.dchi p θ ϑ)) p (P.L p θ)) (e a) (e c)
  change P.DP₂ θ (fun p => (P.jet p θ).chi) p (P.W p θ ϑ) (e a) (e c) = _ at h₁
  change P.DP₂ θ (fun p => P.dchi p θ ϑ) p (P.L p θ) (e a) (e c) = _ at h₂
  simp only [sub_apply,neg_apply,smul_apply,smul_eq_mul] at h₀
  rw [h₁,h.mul_frame hp hθ hL.chi_proj_left,h.mul_frame hp hθ (dchi_left hp hθ ϑ),
    h.act_frame hp hθ,h.curvature_frame hp hθ,h.value_frame hp hθ hW (P.jet p θ).kappa,
    h.value_frame hp hθ hW (P.jet p θ).U,h₂] at h₀
  exact h₀

/-- The torsion equation in a screen pair, solved for the curvature component β. -/
theorem beta_frame (c : Index) : P.beta p θ (e c) =
    -P.DP θ (fun p => one (P.jet p θ).zeta) p (P.L p θ) ![e c] -
      ∑ x, (P.jet p θ).chi (e c) (e x) * ((P.jet p θ).zeta (e x) + (P.jet p θ).U (e x)) := by
  have h₀ := DFunLike.congr_fun (torsion (P := P) hp hθ) (e c)
  simp only [sub_apply,neg_apply] at h₀
  rw [h.mulV_frame hp hθ (P.laws hp hθ).chi_proj_right] at h₀
  have h₁ : P.DP₁ θ (fun p => (P.jet p θ).zeta) p (P.L p θ) (e c) =
    P.DP θ (fun p => one (P.jet p θ).zeta) p (P.L p θ) ![e c] := unone_apply _ _
  rw [h₁] at h₀
  rw [h₀]
  simp only [add_apply,add_comm ((P.jet p θ).U _)]
  ring

end ScreenPair

end Curvature.Optical.AngularGeometry.PositivePhase
