import Curvature.Optical.MassiveShear.CommutatorBounds
import Curvature.Optical.MassiveShear.Residual.Codazzi

/-!
# The contraction of the angular commutator

For `st:fd116-2:angular-equations`. The contraction of the derivative slot and the first tensor
slot of `[D_ω,d_P]Y` is `-(D_NY)(·,A) + 𝔗` with
`𝔗 = A♭(Θ:Y) - (tr Θ)Y(·,A) + Y(Θ(A,·)♯,·) - Θ(Y(A,·)♯,·)`, and `|𝔗| ≤ 5|A||Θ||Y|`.
-/

open Set Module Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Bel.Null (Index)
open _root_.Curvature.Chart (Form)
open Function (update)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O} {p : ℝ × M} {θ : A}

/-- The one-form `𝔗 = W♭(Θ:Y) - (tr Θ)Y(·,W) + Y(Θ(W,·)♯,·) - Θ(Y(W,·)♯,·)`. -/
def twist (D : NormalSlab J E M) (p : ℝ × M) (Θ Y : Form (ℝ × E)) (W : ℝ × E) :
    (ℝ × E) →L[ℝ] ℝ :=
  AngularGeometry.trace (D.metric p) (D.mul p Θ Y.flip) • D.metric p W -
    AngularGeometry.trace (D.metric p) Θ • Y.flip W + D.mul p Θ Y W - D.mul p Y Θ W

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
include hp hθ

/-- A screen form reads only the screen parts of its arguments. -/
theorem form_proj {S : Form (ℝ × E)} (hS : AngularGeometry.pull (P.proj p θ) (two S) = two S) :
    (∀ X Y, S (P.proj p θ X) Y = S X Y) ∧ ∀ X Y, S X (P.proj p θ Y) = S X Y := by
  have hh (X : ℝ × E) : P.proj p θ (P.proj p θ X) = P.proj p θ X := (P.laws hp hθ).proj_proj X
  have h (X Y : ℝ × E) : S (P.proj p θ X) (P.proj p θ Y) = S X Y :=
    DFunLike.congr_fun hS ![X,Y]
  exact ⟨fun X Y => by rw [← h X Y,← h (P.proj p θ X) Y,hh],
    fun X Y => by rw [← h X Y,← h X (P.proj p θ Y),hh]⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] hp hθ in
theorem mul_proj {S C : Form (ℝ × E)} (hS : ∀ X Y, S (P.proj p θ X) Y = S X Y) (X Y : ℝ × E) :
    D.mul p S C (P.proj p θ X) Y = D.mul p S C X Y := by
  have h : S (P.proj p θ X) = S X := ContinuousLinearMap.ext (hS X)
  rw [NormalSlab.mul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h]

section Frame

variable {e : Index → ℝ × E} (h : P.ScreenPair p θ e)
include h

/-- The trace of a screen form in an orthonormal pair. -/
theorem trace_pair {S : Form (ℝ × E)} (hS : ∀ X Y, S (P.proj p θ X) Y = S X Y) :
    AngularGeometry.trace (D.metric p) S = ∑ b, S (e b) (e b) :=
  PhaseSlab.ScreenFrame.trace hp hθ (P := P) (e := e)
    ⟨fun b => (PhaseSlab.mem_iff_proj P hp hθ).mpr (h.fix hp hθ b),h.pair⟩ hS

/-- `𝔗` in an orthonormal pair of the screen. -/
theorem twist_frame {Θ Y : Form (ℝ × E)}
    (hΘ : AngularGeometry.pull (P.proj p θ) (two Θ) = two Θ)
    (hY : AngularGeometry.pull (P.proj p θ) (two Y) = two Y) (W X : ℝ × E) :
    twist D p Θ Y W X = (∑ a, ∑ b, Θ (e a) (e b) * Y (e a) (e b)) * D.metric p W X -
      (∑ a, Θ (e a) (e a)) * Y X W + ∑ b, Θ W (e b) * Y (e b) X - ∑ b, Y W (e b) * Θ (e b) X := by
  obtain ⟨h₁,h₂⟩ := form_proj hp hθ hΘ
  obtain ⟨h₃,h₄⟩ := form_proj hp hθ hY
  rw [twist,sub_apply,add_apply,sub_apply,smul_apply,smul_apply,
    trace_pair hp hθ h (mul_proj (C := Y.flip) h₁),
    trace_pair hp hθ h h₁,mul_frame hp hθ (h.proj hp hθ) h₂,mul_frame hp hθ (h.proj hp hθ) h₄]
  simp only [mul_frame hp hθ (h.proj hp hθ) h₂,ContinuousLinearMap.flip_apply,smul_eq_mul]

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] hp hθ h in
private theorem array_sum_le (S C : Index → Index → ℝ) :
    |∑ a, ∑ b, S a b * C a b| ≤ √(∑ a, ∑ b, S a b ^ 2) * √(∑ a, ∑ b, C a b ^ 2) := by
  simp only [← Fintype.sum_prod_type']
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- `|𝔗| ≤ 5|W||Θ||Y|`. -/
theorem twist_le {Θ Y : Form (ℝ × E)}
    (hΘ : AngularGeometry.pull (P.proj p θ) (two Θ) = two Θ)
    (hY : AngularGeometry.pull (P.proj p θ) (two Y) = two Y) {W : ℝ × E}
    (hW : P.proj p θ W = W) : P.size p θ (one (twist D p Θ Y W)) ≤
      5 * √(D.metric p W W) * P.size p θ (two Θ) * P.size p θ (two Y) := by
  obtain ⟨h₁,h₂⟩ := form_proj hp hθ hΘ
  obtain ⟨h₃,h₄⟩ := form_proj hp hθ hY
  have hl : rowLength (fun c => D.metric p W (e c)) = √(D.metric p W W) := h.length hp hθ hW
  have hw (ℓ : (ℝ × E) →L[ℝ] ℝ) : ℓ W = ∑ c, D.metric p W (e c) * ℓ (e c) := by
    conv_lhs => rw [← hW,h.proj hp hθ W,map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul,smul_eq_mul]
  have n₁ := P.size_nonneg (p := p) (θ := θ) (two Θ)
  have n₂ := P.size_nonneg (p := p) (θ := θ) (two Y)
  have n₃ : 0 ≤ √(D.metric p W W) := Real.sqrt_nonneg _
  have b₁ : P.size p θ (one (AngularGeometry.trace (D.metric p) (D.mul p Θ Y.flip) •
      D.metric p W)) ≤ P.size p θ (two Θ) * P.size p θ (two Y) * √(D.metric p W W) := by
    rw [map_smul,P.size_smul,h.size_one hp hθ,trace_pair hp hθ h (mul_proj (C := Y.flip) h₁)]
    simp only [mul_frame hp hθ (h.proj hp hθ) h₂,ContinuousLinearMap.flip_apply]
    refine mul_le_mul ?_ (le_of_eq hl) (Real.sqrt_nonneg _) (by positivity)
    rw [h.size_two hp hθ,h.size_two hp hθ]
    exact array_sum_le (fun a b => Θ (e a) (e b)) fun a b => Y (e a) (e b)
  have b₂ : P.size p θ (one (AngularGeometry.trace (D.metric p) Θ • Y.flip W)) ≤
      2 * P.size p θ (two Θ) * (√(D.metric p W W) * P.size p θ (two Y)) := by
    rw [map_smul,P.size_smul,trace_pair hp hθ h h₁]
    refine mul_le_mul ?_ ?_ (P.size_nonneg _) (by positivity)
    · refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow,h.size_two hp hθ,Real.sq_sqrt (by positivity)]
      simp only [Fin.sum_univ_two]
      nlinarith [sq_nonneg (Θ (e 0) (e 0) - Θ (e 1) (e 1)),sq_nonneg (Θ (e 0) (e 1)),
        sq_nonneg (Θ (e 1) (e 0)),sq_nonneg (Θ (e 0) (e 0)),sq_nonneg (Θ (e 1) (e 1))]
    · have h₅ : P.size p θ (two Y.flip) = P.size p θ (two Y) := by
        rw [h.size_two hp hθ,h.size_two hp hθ,Finset.sum_comm]
        rfl
      rw [← hl,← h₅,h.size hp hθ,h.size hp hθ]
      exact frameLength_row fun x => hw (Y (e x))
  have b₃ (S C : Form (ℝ × E)) (hS : ∀ X Y, S X (P.proj p θ Y) = S X Y) :
      P.size p θ (one (D.mul p S C W)) ≤
        √(D.metric p W W) * (P.size p θ (two S) * P.size p θ (two C)) := by
    have h₅ : P.size p θ (two (D.mul p S C)) ≤ P.size p θ (two S) * P.size p θ (two C) := by
      rw [h.size hp hθ,h.size hp hθ,h.size hp hθ]
      exact frameLength_mul fun a c => mul_frame hp hθ (h.proj hp hθ) hS _ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₅ n₃)
    rw [← hl,h.size hp hθ,h.size hp hθ]
    exact frameLength_row fun x => hw ((D.mul p S C).flip (e x))
  have b₄ := b₃ Θ Y h₂
  have b₅ := b₃ Y Θ h₄
  rw [twist,map_sub,map_add,map_sub]
  refine (P.size_sub _ _).trans ((add_le_add_left ((P.size_add _ _).trans (add_le_add_left
    (P.size_sub _ _) _)) _).trans ?_)
  nlinarith [mul_nonneg n₃ (mul_nonneg n₁ n₂)]

end Frame

variable (ϑ : TangentSpace 𝓘(ℝ,G) θ) {F : ℝ × M → A → (ℝ × E) [×2]→L[ℝ] ℝ}

theorem theta_pull : AngularGeometry.pull (P.proj p θ) (two (P.jet p θ).theta) =
    two (P.jet p θ).theta := by
  ext m
  change (P.jet p θ).theta ((P.jet p θ).proj (m 0)) ((P.jet p θ).proj (m 1)) = _
  rw [(P.laws hp hθ).theta_proj_left,(P.laws hp hθ).theta_proj_right]
  rfl

/-- The contraction of `[D_ω,d_P]Y` for a tensor which is symmetric at the point. -/
theorem commutator_trace (hF : P.ScreenField F) (hs : ∀ X Y, F p θ ![X,Y] = F p θ ![Y,X]) :
    D.contract p 0 0 (angularCommutator P F p θ ϑ) =
      one (twist D p (P.jet p θ).theta (untwo (F p θ)) (P.W p θ ϑ) -
        untwo (P.DP θ (fun q => F q θ) p (P.N p θ)) (P.W p θ ϑ)) := by
  obtain ⟨e,h,hproj,hf⟩ := exists_pair (P := P) hp hθ
  have hL := P.laws hp hθ
  have hsym (X Y : ℝ × E) : D.metric p X Y = D.metric p Y X := hL.symm X Y
  set W := P.W p θ ϑ with hWd
  set Θ := (P.jet p θ).theta with hΘd
  have hW : P.proj p θ W = W := W_screen hp hθ ϑ
  have hl (ℓ : (ℝ × E) →L[ℝ] ℝ) : ∑ b, D.metric p (e b) W * ℓ (e b) = ℓ W := by
    conv_rhs => rw [← hW,hproj W,map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul,smul_eq_mul,hsym]
  ext m
  have hc (b : Index) : angularCommutator P F p θ ϑ
      (Fin.cons (e b) (Fin.cons (e b) m : Fin 2 → ℝ × E) : Fin 3 → ℝ × E) =
        -(D.metric p (e b) W * untwo (P.DP θ (fun q => F q θ) p (P.N p θ)) (e b) (m 0)) +
          ((D.metric p (e b) W * untwo (F p θ) (D.sharp p (Θ (e b))) (m 0) -
              Θ (e b) (e b) * untwo (F p θ) W (m 0)) +
            (D.metric p (m 0) W * untwo (F p θ) (e b) (D.sharp p (Θ (e b))) -
              Θ (e b) (m 0) * untwo (F p θ) (e b) W)) := by
    have hu (X : ℝ × E) : update (Fin.cons (e b) m : Fin 2 → ℝ × E) 0 X = ![X,m 0] := by
      funext i
      fin_cases i <;> rfl
    have hu' (X : ℝ × E) : update (Fin.cons (e b) m : Fin 2 → ℝ × E) 1 X = ![e b,X] := by
      funext i
      fin_cases i <;> rfl
    have ht : (Fin.cons (e b) m : Fin 2 → ℝ × E) = ![e b,m 0] := by
      funext i
      fin_cases i <;> rfl
    rw [angularCommutator_apply hp hθ ϑ hF,Fin.sum_univ_two,Fin.tail_cons,hu,hu,hu',hu',ht]
    simp only [untwo_apply]
    rfl
  rw [contract_pair hp hθ h (angularCommutator_screen hp hθ ϑ F)]
  simp only [hc]
  have hY : AngularGeometry.pull (P.proj p θ) (two (untwo (F p θ))) = two (untwo (F p θ)) := by
    rw [two_untwo]
    exact hF.screen p hp θ hθ
  have hYs (X Z : ℝ × E) : untwo (F p θ) X Z = untwo (F p θ) Z X := by
    rw [untwo_apply,untwo_apply,hs]
  generalize untwo (F p θ) = Y at *
  generalize untwo (P.DP θ (fun q => F q θ) p (P.N p θ)) = N₁ at *
  obtain ⟨h₁,-⟩ := form_proj hp hθ (theta_pull (P := P) hp hθ)
  obtain ⟨-,h₄⟩ := form_proj hp hθ hY
  have k₁ := hl (N₁.flip (m 0))
  have k₂ := hl ((D.mul p Θ Y).flip (m 0))
  have k₃ : D.mul p Y Θ W (m 0) = ∑ b, Θ (e b) (m 0) * Y (e b) W := by
    rw [mul_frame hp hθ hproj h₄]
    exact Finset.sum_congr rfl fun b _ => by rw [hYs W,mul_comm]
  have k₄ : AngularGeometry.trace (D.metric p) (D.mul p Θ Y.flip) =
      ∑ b, Y (e b) (D.sharp p (Θ (e b))) := trace_pair hp hθ h (mul_proj (C := Y.flip) h₁)
  have k₅ : AngularGeometry.trace (D.metric p) Θ = ∑ b, Θ (e b) (e b) := trace_pair hp hθ h h₁
  have k₆ : D.metric p W (m 0) = D.metric p (m 0) W := hsym _ _
  have k₇ (b : Index) : (D.mul p Θ Y).flip (m 0) (e b) = Y (D.sharp p (Θ (e b))) (m 0) := rfl
  simp only [ContinuousLinearMap.flip_apply] at k₁
  simp only [k₇] at k₂
  change _ = twist D p Θ Y W (m 0) - N₁ W (m 0)
  rw [twist,sub_apply,add_apply,sub_apply,smul_apply,smul_apply,k₃,k₄,k₅,k₆,← k₁,
    show D.mul p Θ Y W (m 0) = _ from k₂.symm,ContinuousLinearMap.flip_apply,hYs (m 0) W]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,smul_eq_mul]
  ring

end Curvature.Optical.MassiveShear
