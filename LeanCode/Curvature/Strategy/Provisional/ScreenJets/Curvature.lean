import Curvature.Optical.MassiveShear.NormalBounds
import Curvature.Strategy.Provisional.ScreenJets.Lengths

/-!
# The five curvature components at one point

For Lemma `st:fd152-3:screen-jets`. In the observer metric `L` and `B` have length `√2`. Cauchy's
inequality bounds the components `α(X,Y)`, `β(X)`, `ρ`, `σ` and `β̲(X)` by the observer length of
the curvature and the lengths of the projected arguments. The component `σ` is half the curvature on
a positive orthonormal screen pair and `B`, `L`.
-/

open Module Manifold IsManifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Strategy.Provisional.ScreenJets

open Dispersive.Rays (betaBar betaBar_apply)
open Optical.AngularGeometry
open Optical.AngularGeometry.PositivePhase (exists_frame beta_apply sigma_pair)
open Optical.MassiveShear (vsize_null)
open Optical.PhaseSlab (size vsize vsize_sq observer_apply)

private theorem two_slots {s u w m : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hw : 0 ≤ w) (h : u ≤ m)
    (h' : w ≤ m) : s * (√2 * u * √2 * w) ≤ 2 * m^2 * s := by
  have h₂ : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  calc
    _ = (√2 * √2) * s * (u * w) := by ring
    _ ≤ (√2 * √2) * s * (m * m) := mul_le_mul_of_nonneg_left
      (mul_le_mul h h' hw (hu.trans h)) (by rw [h₂]; positivity)
    _ = _ := by rw [h₂]; ring

private theorem one_slot {s u m : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (h : u ≤ m) :
    1/2 * (s * (u * √2 * √2 * √2)) ≤ 2 * m * s := by
  have h₂ : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  have h₃ : √2 ≤ (2:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  calc
    _ = 1/2 * ((√2 * √2) * s) * (u * √2) := by ring
    _ ≤ 1/2 * ((√2 * √2) * s) * (m * 2) := mul_le_mul_of_nonneg_left
      (mul_le_mul h h₃ (Real.sqrt_nonneg 2) (hu.trans h)) (by rw [h₂]; positivity)
    _ = _ := by rw [h₂]; ring

private theorem no_slot (s : ℝ) : 1/4 * (s * (√2 * √2 * √2 * √2)) = s := by
  have h₂ : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  calc
    _ = 1/4 * s * ((√2 * √2) * (√2 * √2)) := by ring
    _ = _ := by rw [h₂]; ring

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] {D : NormalSlab J E M}
    {p : ℝ × M}

/-- Cauchy's inequality for the values of the curvature. -/
theorem four_le (hp : p.1 ∈ J.carrier) (X Y Z U : ℝ × E) : |D.four p X Y Z U| ≤
    size D p (D.riem p) * (vsize D p X * vsize D p Y * vsize D p Z * vsize D p U) := by
  have h := apply_le (D := D) hp (D.riem p) ![X,Y,Z,U]
  rw [Fin.prod_univ_four] at h
  exact h

variable [IsManifold 𝓘(ℝ,E) ∞ M] [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A]
    [ChartedSpace G A] [IsManifold 𝓘(ℝ,G) ∞ A] {O : Set A} (P : PositivePhase D G O) {θ : A}
    (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
include hp hθ

theorem vsize_L : vsize D p (P.L p θ) = √2 := by
  have h := vsize_null (P := P) hp hθ 1 0
  rw [one_smul,zero_smul,add_zero] at h
  rw [← Real.sqrt_sq (show 0 ≤ vsize D p (P.L p θ) from Real.sqrt_nonneg _),h]
  norm_num

theorem vsize_B : vsize D p (P.B p θ) = √2 := by
  have h := vsize_null (P := P) hp hθ 0 1
  rw [one_smul,zero_smul,zero_add] at h
  rw [← Real.sqrt_sq (show 0 ≤ vsize D p (P.B p θ) from Real.sqrt_nonneg _),h]
  norm_num

/-- The bounds of `α`, `β` and `β̲` on arguments with projections of length at most `m`, and the
bound of `ρ`. -/
theorem components_le {m : ℝ} {X Y : ℝ × E} (hX : vsize D p (P.proj p θ X) ≤ m)
    (hY : vsize D p (P.proj p θ Y) ≤ m) :
    |P.alpha p θ X Y| ≤ 2 * m^2 * size D p (D.riem p) ∧
      |P.beta p θ X| ≤ 2 * m * size D p (D.riem p) ∧ |P.rho p θ| ≤ size D p (D.riem p) ∧
      |betaBar P p θ X| ≤ 2 * m * size D p (D.riem p) := by
  have hs := Optical.PhaseSlab.size_nonneg D (p := p) (D.riem p)
  have hx : 0 ≤ vsize D p (P.proj p θ X) := Real.sqrt_nonneg _
  have hy : 0 ≤ vsize D p (P.proj p θ Y) := Real.sqrt_nonneg _
  have hL := vsize_L P hp hθ
  have hB := vsize_B P hp hθ
  have h₁ := four_le (D := D) hp (P.L p θ) (P.proj p θ X) (P.L p θ) (P.proj p θ Y)
  have h₂ := four_le (D := D) hp (P.proj p θ X) (P.L p θ) (P.B p θ) (P.L p θ)
  have h₃ := four_le (D := D) hp (P.B p θ) (P.L p θ) (P.B p θ) (P.L p θ)
  have h₄ := four_le (D := D) hp (P.proj p θ X) (P.B p θ) (P.B p θ) (P.L p θ)
  rw [hL] at h₁
  rw [hL,hB] at h₂ h₃ h₄
  refine ⟨h₁.trans (two_slots hs hx hy hX hY),?_,?_,?_⟩
  · rw [beta_apply,abs_mul,abs_of_pos one_half_pos]
    exact (mul_le_mul_of_nonneg_left h₂ one_half_pos.le).trans (one_slot hs hx hX)
  · rw [PositivePhase.rho,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
    exact (mul_le_mul_of_nonneg_left h₃ (by norm_num)).trans (no_slot _).le
  · rw [betaBar_apply,abs_mul,abs_of_pos one_half_pos]
    exact (mul_le_mul_of_nonneg_left h₄ one_half_pos.le).trans (one_slot hs hx hX)

/-- The component `σ` is at most the observer length of the curvature. -/
theorem sigma_le (hv : D.Vacuum) (o : D.Oriented) :
    |P.sigma o p θ| ≤ size D p (D.riem p) := by
  obtain ⟨b,hb⟩ := exists_frame (P := P) hp hθ (o.fibre p)
  have hs := Optical.PhaseSlab.size_nonneg D (p := p) (D.riem p)
  set s := size D p (D.riem p)
  have ht (i : Slot) (hi : i ≠ 0) (h₃ : i ≠ 3) : P.proj p θ (b i) = b i ∧
      vsize D p (b i) = 1 := by
    have h₁ : D.metric p (b i) (D.T p) = 0 := by rw [← hb.time,hb.pair,if_neg hi]
    have h₂ : D.metric p (b i) (P.N p θ) = 0 := by rw [← hb.normal,hb.pair,if_neg h₃]
    refine ⟨Jet.Laws.proj_eq (j := P.jet p θ) h₁ h₂,?_⟩
    have h₄ : D.metric p (D.T p) (b i) = 0 := by rw [← hb.time,hb.pair,if_neg hi.symm]
    have h₅ : vsize D p (b i) ^ 2 = 1 := by
      rw [vsize_sq D hp,observer_apply,h₄,hb.pair,if_pos rfl,if_neg hi]
      norm_num
    exact (pow_eq_one_iff_of_nonneg (Real.sqrt_nonneg _) two_ne_zero).mp h₅
  obtain ⟨h₁,h₂⟩ := ht 1 (by decide) (by decide)
  obtain ⟨h₃,h₄⟩ := ht 2 (by decide) (by decide)
  have h := sigma_pair hp hθ hv o h₁ h₃
  have hvol : D.volume o p ![D.T p,P.N p θ,b 1,b 2] = 1 := hb.positive
  rw [hvol,mul_one] at h
  have h₅ := four_le (D := D) hp (b 1) (b 2) (P.B p θ) (P.L p θ)
  rw [h₂,h₄,vsize_L P hp hθ,vsize_B P hp hθ,h,abs_mul,abs_two,one_mul,one_mul,
    Real.mul_self_sqrt (by norm_num)] at h₅
  linarith

end Curvature.Strategy.Provisional.ScreenJets
