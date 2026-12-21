import Curvature.Registration.FamilyParameters

/-!
# Constants for a registered family

Definition 125.5 (st:fm188-1:family) allows independent constants.
For Theorem 125.13 (st:a2-registered-family:windows) choose them
uniformly from M and the multiplicity of the harmonic cover.
-/

open Set
open scoped Real
noncomputable section

namespace Curvature.Registration

structure FamilyConstants where
  C : ℝ
  C' : ℝ
  N : ℕ
  cb : ℝ
  C₀ : ℝ
  Λ : ℝ
  Rin : ℝ
  R₁ : ℝ
  RU : ℝ
  RV : ℝ
  R₂ : ℝ
  C_pos : 0 < C
  C'_ge : 1 ≤ C'
  speed : C₀ < cb
  C₀_pos : 0 < C₀
  one_le : 1 ≤ Λ
  pos : 0 < Rin
  inner : Rin < R₁
  middle : R₁ < RU
  outer : RU < RV
  margin : RV < R₂
  preserved : 4*R₂ < 1

namespace FamilyConstants
variable (F : FamilyConstants)

def ℓ (d : ℝ) := F.C * d
def radius (d τ : ℝ) := F.R₁ - F.cb * (τ + F.ℓ d)

theorem Λ_pos : 0 < F.Λ := zero_lt_one.trans_le F.one_le
theorem cb_pos : 0 < F.cb := F.C₀_pos.trans F.speed
theorem R₁_pos : 0 < F.R₁ := F.pos.trans F.inner
theorem R₁_lt : F.R₁ < F.R₂ := F.middle.trans (F.outer.trans F.margin)
theorem R₂_pos : 0 < F.R₂ := F.R₁_pos.trans F.R₁_lt

theorem radii : 0 < F.Rin ∧ F.Rin < F.R₁ ∧ F.R₁ < F.RU ∧ F.RU < F.RV ∧ F.RV < F.R₂ :=
  ⟨F.pos,F.inner,F.middle,F.outer,F.margin⟩

end FamilyConstants

namespace FamilyParameters
variable (p : FamilyParameters)

def familyConstants (N : ℕ) : FamilyConstants where
  C := C
  C' := 6*p.M
  N := N
  cb := p.cb
  C₀ := p.C₀
  Λ := 9*p.A
  Rin := p.Rin
  R₁ := p.R₁
  RU := p.RU
  RV := p.RV
  R₂ := p.R₂
  C_pos := C_pos
  C'_ge := by linarith [p.one_le]
  speed := by rw [cb]; linarith
  C₀_pos := p.C₀_pos
  one_le := by linarith [p.A_ge]
  pos := p.radii.1
  inner := p.radii.2.1
  middle := p.radii.2.2.1
  outer := p.radii.2.2.2.1
  margin := p.radii.2.2.2.2.1
  preserved := by linarith [p.chart_margin,p.radii.2.2.2.2.2.1,p.radii.2.2.2.2.2.2]

theorem family_radius (N : ℕ) {d : ℝ} (hd : d ≤ p.c) :
    (p.R₁+p.Rin)/2 ≤ (p.familyConstants N).radius d 0 := by
  have hh := (p.c_bounds.mp hd).2.2.2.2.1
  rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) C_pos) p.cb_pos)] at hh
  change _ ≤ p.R₁ - p.cb * (0 + C * d)
  linarith

theorem family_comparison (N : ℕ) :
    p.M ≤ (p.familyConstants N).Λ ∧ p.C₀ ≤ (p.familyConstants N).Λ ∧
      5/4 ≤ (p.familyConstants N).Λ := by
  have h : √p.A ≤ p.A := le_of_sq_le_sq
    (by rw [Real.sq_sqrt p.A_pos.le]; nlinarith [p.A_ge]) p.A_pos.le
  change p.M ≤ 9 * p.A ∧ 3 * √p.A ≤ 9 * p.A ∧ 5/4 ≤ 9 * p.A
  exact ⟨by rw [A]; linarith [p.one_le],by linarith [p.A_pos],by linarith [p.A_ge]⟩

end FamilyParameters
end Curvature.Registration
