import Curvature.Optical.AngularGeometry.FrameBounds
import Curvature.Optical.AngularGeometry.ScreenNorm
import Curvature.Optical.AngularGeometry.ShearTransport

/-!
# One coefficient for the two angular equations

`st:fd114-1:shear`. The pair `Y = (𝔡χ, 𝔡ζ)` satisfies `|∇_L Y| ≤ m|Y| + f` in the square-sum norm.
The diagonal terms of the two transport equations share the factor `2|χ| + |d|`. The other term
which is linear in `Y` costs `|U| + |ζ|`, and all remaining products are bounded in an orthonormal
frame.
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

section Definitions

variable {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)

/-- The curvature sum `R = |α| + |β| + |ρ| + |σ|`. -/
def curvatureSize (o : D.Oriented) (p : ℝ × M) (θ : A) : ℝ :=
  P.size p θ (two (P.alpha p θ)) + P.size p θ (one (P.beta p θ)) + |P.rho p θ| + |P.sigma o p θ|

/-- The coefficient `m = 2|χ| + |d| + |ζ| + |U|`. -/
def shearRate (p : ℝ × M) (θ : A) : ℝ :=
  2 * P.size p θ (two (P.jet p θ).chi) + |(P.jet p θ).d| + P.size p θ (one (P.jet p θ).zeta) +
    P.size p θ (one (P.jet p θ).U)

/-- The source
`f = |W|(|∇̸χ| + |∇̸ζ| + 3R + (|κ| + 5|U|)|χ| + 2|U||ζ| + |χ|(|η| + |d|))`. -/
def shearSource (o : D.Oriented) (p : ℝ × M) (θ : A) (ϑ : TangentSpace 𝓘(ℝ,G) θ) : ℝ :=
  √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) *
    (P.size p θ (P.nabla θ (fun p => two (P.jet p θ).chi) p) +
      P.size p θ (P.nabla θ (fun p => one (P.jet p θ).zeta) p) + 3 * P.curvatureSize o p θ +
      (P.size p θ (one (P.jet p θ).kappa) + 5 * P.size p θ (one (P.jet p θ).U)) *
        P.size p θ (two (P.jet p θ).chi) +
      2 * P.size p θ (one (P.jet p θ).U) * P.size p θ (one (P.jet p θ).zeta) +
      P.size p θ (two (P.jet p θ).chi) *
        (P.size p θ (two (P.jet p θ).eta) + |(P.jet p θ).d|))

end Definitions

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A]
    {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O} {p : ℝ × M} {θ : A}

namespace ScreenPair

variable (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) {e : Index → ℝ × E} (h : P.ScreenPair p θ e)
include hp hθ h

/-- A screen vector in an orthonormal pair. -/
theorem expand {X : ℝ × E} (hX : P.proj p θ X = X) : X = ∑ a, D.metric p X (e a) • e a :=
  hX.symm.trans (h.proj hp hθ X)

/-- The vector of a screen covector in an orthonormal pair. -/
theorem sharp {a : (ℝ × E) →L[ℝ] ℝ} (ha : ∀ X, a (P.proj p θ X) = a X) :
    D.sharp p a = ∑ c, a (e c) • e c := by
  have hs (X : ℝ × E) : D.metric p (D.sharp p a) X = a X := (P.laws hp hθ).sharp_pair a X
  have hX : P.proj p θ (D.sharp p a) = D.sharp p a := (P.laws hp hθ).ext fun Z => by
    refine (proj_pair hp hθ _ Z).trans ?_
    rw [hs]
    exact (ha Z).trans (hs Z).symm
  refine (h.expand hp hθ hX).trans (sum_congr rfl fun c _ => ?_)
  rw [hs]

theorem length {X : ℝ × E} (hX : P.proj p θ X = X) :
    rowLength (fun a => D.metric p X (e a)) = √(D.metric p X X) := by
  rw [rowLength,← h.size_one hp hθ,size_flat hp hθ ((P.plane_proj hp hθ).mpr hX) h]

/-- The product of two forms. -/
theorem mul_le {S C : Form (ℝ × E)} (hC : ∀ X Y, C (P.proj p θ X) Y = C X Y) :
    P.size p θ (two (D.mul p S C)) ≤ P.size p θ (two S) * P.size p θ (two C) := by
  simp only [h.size hp hθ]
  refine frameLength_mul fun a c => ?_
  change C (D.sharp p (S (e a))) (e c) = _
  have hs (X : ℝ × E) : D.metric p (D.sharp p (S (e a))) X = S (e a) X :=
    (P.laws hp hθ).sharp_pair _ X
  rw [← hC,h.proj hp hθ]
  simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,smul_eq_mul,hs]

/-- The product of a form and a covector. -/
theorem mulV_le {S : Form (ℝ × E)} (hS : ∀ X Y, S X (P.proj p θ Y) = S X Y)
    (a : (ℝ × E) →L[ℝ] ℝ) :
    P.size p θ (one (D.mulV p S a)) ≤ P.size p θ (two S) * P.size p θ (one a) := by
  simp only [h.size hp hθ]
  refine frameLength_mulV fun x => ?_
  change S (e x) (D.sharp p a) = _
  have hs (X : ℝ × E) : D.metric p (D.sharp p a) X = a X := (P.laws hp hθ).sharp_pair _ X
  rw [← hS,h.proj hp hθ]
  simp only [map_sum,map_smul,smul_eq_mul,hs]
  exact sum_congr rfl fun d _ => mul_comm _ _

/-- The value of a covector on a screen vector. -/
theorem value_le {X : ℝ × E} (hX : P.proj p θ X = X) (a : (ℝ × E) →L[ℝ] ℝ) :
    |a X| ≤ √(D.metric p X X) * P.size p θ (one a) := by
  rw [← h.length hp hθ hX,h.size hp hθ]
  conv_lhs => rw [h.expand hp hθ hX]
  exact covector_le a _

/-- The section derivative in the direction of a screen vector. -/
theorem nabla_le {r : ℕ} {X : ℝ × E} (hX : P.proj p θ X = X)
    (F : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) :
    P.size p θ (P.DP θ F p X) ≤ √(D.metric p X X) * P.size p θ (P.nabla θ F p) := by
  rw [← h.length hp hθ hX,h.size hp hθ,h.size hp hθ]
  refine frameLength_insert fun x => ?_
  have hd (Y : ℝ × E) : P.DP θ F p Y = ((pullL (P.proj p θ)).comp
      (D.covT p fun p' => pull (P.proj p' θ) (F p'))) Y := rfl
  conv_lhs => rw [h.expand hp hθ hX,hd,map_sum,_root_.sum_apply]
  refine sum_congr rfl fun c _ => ?_
  rw [map_smul,nabla_apply,Fin.insertNth_apply_same,h.fix hp hθ]
  rfl

variable (ϑ : TangentSpace 𝓘(ℝ,G) θ)

/-- The action `J_{W,U}` on tensors of rank `r` costs `2r|W||U|`. -/
theorem act_le {r : ℕ} (T : (ℝ × E) [×r]→L[ℝ] ℝ) : P.size p θ (P.act p θ ϑ T) ≤
    2 * r * √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) * P.size p θ (one (P.jet p θ).U) *
      P.size p θ T := by
  have hW := W_screen (P := P) hp hθ ϑ
  have hU (X : ℝ × E) : (P.jet p θ).U (P.proj p θ X) = (P.jet p θ).U X := (P.laws hp hθ).U_proj X
  rw [← h.length hp hθ hW,h.size hp hθ,h.size hp hθ,h.size hp hθ,frameLength_one]
  exact frameLength_action (e := e) (h.sharp hp hθ hU) (h.expand hp hθ hW) T

/-- A screen vector in the first slot of a form. -/
theorem row_le {X : ℝ × E} (hX : P.proj p θ X = X) (S : Form (ℝ × E)) :
    P.size p θ (one (S X)) ≤ √(D.metric p X X) * P.size p θ (two S) := by
  rw [← h.length hp hθ hX,h.size hp hθ,h.size hp hθ]
  refine frameLength_row fun x => ?_
  conv_lhs => rw [h.expand hp hθ hX]
  simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,smul_eq_mul]

end ScreenPair

section Equations

variable (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (ϑ : TangentSpace 𝓘(ℝ,G) θ)
include hp hθ

theorem dchi_left (X Y : ℝ × E) : P.dchi p θ ϑ (P.proj p θ X) Y = P.dchi p θ ϑ X Y := by
  simp only [dchi,dang₂,dang,untwo_apply,pull_apply]
  refine congrArg _ (funext fun i => ?_)
  refine Fin.cases ?_ (fun _ => rfl) i
  exact (P.laws hp hθ).proj_proj X

theorem dchi_right (X Y : ℝ × E) : P.dchi p θ ϑ X (P.proj p θ Y) = P.dchi p θ ϑ X Y := by
  simp only [dchi,dang₂,dang,untwo_apply,pull_apply]
  refine congrArg _ (funext fun i => ?_)
  refine Fin.cases rfl (fun j => ?_) i
  rw [Subsingleton.elim j 0]
  exact (P.laws hp hθ).proj_proj Y

variable (hv : D.Vacuum) (o : D.Oriented)
include hv o

/-- The equation for `C = 𝔡χ` with its diagonal factor. -/
theorem dchi_bound : P.size p θ (two (P.DP₂ θ (fun p => P.dchi p θ ϑ) p (P.L p θ))) ≤
    (2 * P.size p θ (two (P.jet p θ).chi) + |(P.jet p θ).d|) * P.size p θ (two (P.dchi p θ ϑ)) +
      √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) *
        (P.size p θ (P.nabla θ (fun p => two (P.jet p θ).chi) p) +
          (P.size p θ (one (P.jet p θ).kappa) + 5 * P.size p θ (one (P.jet p θ).U)) *
            P.size p θ (two (P.jet p θ).chi) + 3 * P.size p θ (one (P.beta p θ))) := by
  obtain ⟨b,hb⟩ := exists_frame (P := P) hp hθ (o.fibre p)
  have h := hb.screenPair hp hθ
  have hL := P.laws hp hθ
  have hW := W_screen (P := P) hp hθ ϑ
  have b₁ : P.size p θ (two (P.DP₂ θ (fun p => (P.jet p θ).chi) p (P.W p θ ϑ))) ≤ _ :=
    (congrArg (P.size p θ) (two_untwo _)).trans_le (h.nabla_le hp hθ hW _)
  have b₂ := h.mul_le hp hθ (S := P.dchi p θ ϑ) (C := (P.jet p θ).chi) hL.chi_proj_left
  have b₃ := h.mul_le hp hθ (S := (P.jet p θ).chi) (C := P.dchi p θ ϑ) (dchi_left hp hθ ϑ)
  have b₄ : |(P.jet p θ).kappa (P.W p θ ϑ) + (P.jet p θ).U (P.W p θ ϑ)| ≤ _ :=
    (abs_add_le _ _).trans (add_le_add (h.value_le hp hθ hW _) (h.value_le hp hθ hW _))
  have b₅ : P.size p θ (two (P.act₂ p θ ϑ (P.jet p θ).chi)) ≤ _ :=
    (congrArg (P.size p θ) (two_untwo _)).trans_le (h.act_le hp hθ ϑ _)
  have b₆ : P.size p θ (two (P.curvAlpha p θ ϑ)) ≤ 3 * √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) *
      P.size p θ (one (P.beta p θ)) := by
    rw [← h.length hp hθ hW,h.size_two hp hθ,h.size_one hp hθ]
    refine (curvAlpha_length hp hθ ϑ hb).trans_le ?_
    have h₂ : 2 * √2 ≤ 3 := by
      have h₃ := Real.sqrt_nonneg (2:ℝ)
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  have b₇ := mul_le_mul_of_nonneg_right b₄ (P.size_nonneg (p := p) (θ := θ) (two (P.jet p θ).chi))
  rw [transport_dchi hp hθ ϑ hv]
  simp only [map_sub,map_neg,map_smul]
  refine (P.size_sub _ _).trans ?_
  refine (add_le_add ((P.size_sub _ _).trans (add_le_add ((P.size_sub _ _).trans (add_le_add
    ((P.size_sub _ _).trans (add_le_add ((P.size_sub _ _).trans (add_le_add ((P.size_sub _ _).trans
      (add_le_add (P.size_neg _).le le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl).trans ?_
  rw [P.size_smul,P.size_smul]
  push_cast at b₅
  nlinarith [b₁,b₂,b₃,b₅,b₆,b₇]

/-- The equation for `Z = 𝔡ζ` with its diagonal factor. -/
theorem dzeta_bound : P.size p θ (one (P.DP₁ θ (fun p => P.dzeta p θ ϑ) p (P.L p θ))) ≤
    (2 * P.size p θ (two (P.jet p θ).chi) + |(P.jet p θ).d|) * P.size p θ (one (P.dzeta p θ ϑ)) +
      ((P.size p θ (one (P.jet p θ).U) + P.size p θ (one (P.jet p θ).zeta)) *
        P.size p θ (two (P.dchi p θ ϑ)) + √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) *
        (P.size p θ (P.nabla θ (fun p => one (P.jet p θ).zeta) p) +
          2 * P.size p θ (one (P.jet p θ).U) * P.size p θ (one (P.jet p θ).zeta) +
          P.size p θ (two (P.jet p θ).chi) * (P.size p θ (two (P.jet p θ).eta) + |(P.jet p θ).d|) +
          3 * (P.size p θ (two (P.alpha p θ)) + |P.rho p θ| + |P.sigma o p θ|))) := by
  obtain ⟨b,hb⟩ := exists_frame (P := P) hp hθ (o.fibre p)
  have h := hb.screenPair hp hθ
  have hL := P.laws hp hθ
  have hW := W_screen (P := P) hp hθ ϑ
  have b₁ : P.size p θ (one (P.DP₁ θ (fun p => (P.jet p θ).zeta) p (P.W p θ ϑ))) ≤ _ :=
    (congrArg (P.size p θ) (one_unone _)).trans_le (h.nabla_le hp hθ hW _)
  have b₂ : P.size p θ (one (P.act₁ p θ ϑ (P.jet p θ).zeta)) ≤ _ :=
    (congrArg (P.size p θ) (one_unone _)).trans_le (h.act_le hp hθ ϑ _)
  have b₃ : P.size p θ (one (D.mulV p (P.dchi p θ ϑ) ((P.jet p θ).U + (P.jet p θ).zeta))) ≤
      P.size p θ (two (P.dchi p θ ϑ)) *
        (P.size p θ (one (P.jet p θ).U) + P.size p θ (one (P.jet p θ).zeta)) := by
    refine (h.mulV_le hp hθ (dchi_right hp hθ ϑ) _).trans
      (mul_le_mul_of_nonneg_left ?_ (P.size_nonneg _))
    rw [map_add]
    exact P.size_add _ _
  have b₄ : P.size p θ (one (P.dzeta p θ ϑ + (P.jet p θ).eta (P.W p θ ϑ) -
      (P.jet p θ).d • D.metric p (P.W p θ ϑ))) ≤ P.size p θ (one (P.dzeta p θ ϑ)) +
        √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) * P.size p θ (two (P.jet p θ).eta) +
          |(P.jet p θ).d| * √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) := by
    rw [map_sub,map_add,map_smul]
    refine (P.size_sub _ _).trans (add_le_add ((P.size_add _ _).trans
      (add_le_add le_rfl (h.row_le hp hθ hW _))) (le_of_eq ?_))
    rw [P.size_smul,size_flat hp hθ ((P.plane_proj hp hθ).mpr hW) h]
  have b₅ := (h.mulV_le hp hθ (S := (P.jet p θ).chi) hL.chi_proj_right (P.dzeta p θ ϑ +
    (P.jet p θ).eta (P.W p θ ϑ) - (P.jet p θ).d • D.metric p (P.W p θ ϑ))).trans
      (mul_le_mul_of_nonneg_left b₄ (P.size_nonneg _))
  have b₆ : P.size p θ (one (P.curvBeta o p θ ϑ)) ≤ 3/2 * √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) *
      (|P.rho p θ| + |P.sigma o p θ| + P.size p θ (two (P.alpha p θ))) := by
    rw [← h.length hp hθ hW,h.size_two hp hθ,h.size_one hp hθ]
    exact curvBeta_length hp hθ ϑ o hb
  have hw := Real.sqrt_nonneg (D.metric p (P.W p θ ϑ) (P.W p θ ϑ))
  have hR : 0 ≤ |P.rho p θ| + |P.sigma o p θ| + P.size p θ (two (P.alpha p θ)) :=
    add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (P.size_nonneg _)
  have hx := mul_nonneg (P.size_nonneg (p := p) (θ := θ) (two (P.jet p θ).chi))
    (P.size_nonneg (p := p) (θ := θ) (one (P.dzeta p θ ϑ)))
  have hd := mul_nonneg (abs_nonneg (P.jet p θ).d)
    (P.size_nonneg (p := p) (θ := θ) (one (P.dzeta p θ ϑ)))
  rw [transport_dzeta hp hθ ϑ hv o]
  simp only [map_sub,map_neg]
  refine (P.size_sub _ _).trans ?_
  refine (add_le_add ((P.size_sub _ _).trans (add_le_add ((P.size_sub _ _).trans (add_le_add
    ((P.size_sub _ _).trans (add_le_add (P.size_neg _).le le_rfl)) le_rfl)) b₅)) le_rfl).trans ?_
  push_cast at b₂
  nlinarith [b₁,b₂,b₃,b₆,mul_nonneg hw hR]

/-- `|∇_L Y| ≤ m|Y| + f` for the pair `Y = (𝔡χ, 𝔡ζ)` with the square-sum norm, at every point of
the slab, including its caps. -/
theorem shear_bound :
    √(P.size p θ (two (P.DP₂ θ (fun p => P.dchi p θ ϑ) p (P.L p θ))) ^ 2 +
        P.size p θ (one (P.DP₁ θ (fun p => P.dzeta p θ ϑ) p (P.L p θ))) ^ 2) ≤
      P.shearRate p θ * √(P.size p θ (two (P.dchi p θ ϑ)) ^ 2 +
        P.size p θ (one (P.dzeta p θ ϑ)) ^ 2) + P.shearSource o p θ ϑ := by
  have hn {r : ℕ} (F : (ℝ × E) [×r]→L[ℝ] ℝ) : 0 ≤ P.size p θ F := P.size_nonneg F
  have hw := Real.sqrt_nonneg (D.metric p (P.W p θ ϑ) (P.W p θ ϑ))
  have hd := abs_nonneg (P.jet p θ).d
  have hr := abs_nonneg (P.rho p θ)
  have hs := abs_nonneg (P.sigma o p θ)
  have hc : P.size p θ (two (P.dchi p θ ϑ)) ≤ √(P.size p θ (two (P.dchi p θ ϑ)) ^ 2 +
      P.size p θ (one (P.dzeta p θ ϑ)) ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hu := mul_le_mul_of_nonneg_left hc (add_nonneg (hn (one (P.jet p θ).U))
    (hn (one (P.jet p θ).zeta)))
  refine (pair_bound (hn _) (hn _) ?_ ?_ ?_ (dchi_bound hp hθ ϑ hv o)
    (dzeta_bound hp hθ ϑ hv o)).trans ?_
  · have := hn (two (P.jet p θ).chi)
    positivity
  · have := hn (P.nabla θ (fun p => two (P.jet p θ).chi) p)
    have := hn (one (P.jet p θ).kappa)
    have := hn (one (P.jet p θ).U)
    have := hn (two (P.jet p θ).chi)
    have := hn (one (P.beta p θ))
    positivity
  · have := hn (P.nabla θ (fun p => one (P.jet p θ).zeta) p)
    have := hn (one (P.jet p θ).zeta)
    have := hn (one (P.jet p θ).U)
    have := hn (two (P.jet p θ).chi)
    have := hn (two (P.jet p θ).eta)
    have := hn (two (P.alpha p θ))
    have := hn (two (P.dchi p θ ϑ))
    positivity
  · rw [shearRate,shearSource,curvatureSize]
    nlinarith [hu]

end Equations

end Curvature.Optical.AngularGeometry.PositivePhase
