import Curvature.Optical.Buffer.Angular.GlobalSymbols
import Curvature.Optical.Buffer.CapFamilies

/-!
# The scalar excess test of the ray input

Step 2 of `st:a19-angular-assembly:main`. Let `Y_ω` be a residual of the shear with
`|χ̂_ω - Y_ω| ≤ C_Xη`. Since `χ_ω - Y_ω = (χ̂_ω - Y_ω) + τ_ωγ_ω/2`, the increments
`H = χ_ω - χ_ν` and `D = Y_ω - Y_ν` satisfy `|H - D| ≤ C_excη/2`, and so
`|H|² ≤ C_excη|H| + |D|²`. The positive part of the excess is at most `|D|²`, whose `L²(dV)` norm
is the square of the fourth norm of D.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open PhaseSlab (chiHat size size_add size_neg size_nonneg size_smul slabVolume slabVolume_carrier
  tau)

/-- The norm of the square in `L²` is the square of the norm in `L⁴`. -/
theorem square_norm_four {X : Type*} [MeasurableSpace X] {μ : Measure X} {y : X → ℝ}
    (hy : ∀ x, 0 ≤ y x) : eLpNorm (fun x => y x ^ 2) 2 μ = eLpNorm y 4 μ ^ 2 := by
  have h := eLpNorm_norm_rpow (p := 2) (μ := μ) y (q := 2) two_pos
  rw [ENNReal.ofReal_ofNat,show (2:ℝ≥0∞) * 2 = 4 by norm_num,ENNReal.rpow_two] at h
  rw [← h]
  refine congrArg (eLpNorm · 2 μ) (funext fun x => ?_)
  rw [Real.norm_of_nonneg (hy x),Real.rpow_two]

/-- The scalar inequality `a² ≤ Ea + y²` for `a ≤ y + z` and `2z ≤ E`. -/
theorem excess_le {a y z E : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (h : a ≤ y + z) (hz : 2*z ≤ E) :
    max (a^2 - E*a) 0 ≤ y^2 := by
  refine max_le ?_ (sq_nonneg y)
  have h1 : 2*z*a ≤ E*a := mul_le_mul_of_nonneg_right hz ha
  rcases le_or_gt a z with h2 | h2
  · nlinarith [sq_nonneg y]
  · nlinarith [sq_nonneg z]

variable {q : RayChoices} {S η : ℝ} (D : FixedInput q.toFixedChoices S η)
  (Y : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ) {CX CY Cτ : ℝ}

/-- `|χ_ω - χ_ν| ≤ |Y_ω - Y_ν| + (2C_X + C_τ)η` at every point of the slab. -/
theorem shear_increment_le {p : ℝ × Space}
    (hX : ∀ θ, size D.slab p (two (chiHat D.phase p θ) - Y p θ) ≤ CX*η)
    (hT : ∀ θ, D.formLength p (tau D.phase p θ • (D.phase.jet p θ).gamma) ≤ Cτ*η) (θ ν : Sphere) :
    D.formLength p (D.chi θ p - D.chi ν p) ≤
      size D.slab p (Y p θ - Y p ν) + (2*CX + Cτ)*η := by
  have h1 (α : Sphere) : two (D.chi α p) = Y p α + (two (chiHat D.phase p α) - Y p α) +
      (1/2 : ℝ) • two (tau D.phase p α • (D.phase.jet p α).gamma) := by
    have h : D.chi α p = chiHat D.phase p α +
        (1/2 : ℝ) • (tau D.phase p α • (D.phase.jet p α).gamma) := by
      rw [chiHat,smul_smul,one_div_mul_eq_div]
      exact (sub_add_cancel _ _).symm
    rw [h,map_add,map_smul]
    abel
  have h2 (α : Sphere) : size D.slab p ((1/2 : ℝ) •
      two (tau D.phase p α • (D.phase.jet p α).gamma)) ≤ Cτ*η/2 := by
    rw [size_smul,abs_of_pos one_half_pos]
    have h := hT α
    rw [BufferSlab.formLength] at h
    linarith
  have h3 : two (D.chi θ p - D.chi ν p) = (Y p θ - Y p ν) +
      ((two (chiHat D.phase p θ) - Y p θ) + -(two (chiHat D.phase p ν) - Y p ν) +
        ((1/2 : ℝ) • two (tau D.phase p θ • (D.phase.jet p θ).gamma) +
          -((1/2 : ℝ) • two (tau D.phase p ν • (D.phase.jet p ν).gamma)))) := by
    rw [map_sub,h1 θ,h1 ν]
    abel
  rw [BufferSlab.formLength,h3]
  refine (size_add _ _ _).trans (add_le_add le_rfl ?_)
  refine (size_add _ _ _).trans ?_
  have h4 := size_add D.slab (p := p) (two (chiHat D.phase p θ) - Y p θ)
    (-(two (chiHat D.phase p ν) - Y p ν))
  have h5 := size_add D.slab (p := p)
    ((1/2 : ℝ) • two (tau D.phase p θ • (D.phase.jet p θ).gamma))
      (-((1/2 : ℝ) • two (tau D.phase p ν • (D.phase.jet p ν).gamma)))
  rw [size_neg] at h4 h5
  linarith [hX θ,hX ν,h2 θ,h2 ν]

/-- The scalar excess test for every residual Y of the shear with a pointwise bound of `χ̂ - Y` and
an increment of Y in `L⁴(dV)`. -/
theorem excess_of_split (h0 : 0 ≤ CY) (hC : 4*CX + 2*Cτ ≤ q.Cexc) (hC' : CY^2 ≤ q.Cexc)
    (hX : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ,
      size D.slab p (two (chiHat D.phase p θ) - Y p θ) ≤ CX*η)
    (hT : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ,
      D.formLength p (tau D.phase p θ • (D.phase.jet p θ).gamma) ≤ Cτ*η)
    (hY : ∀ θ ν : Sphere, eLpNorm (fun p => size D.slab p (Y p θ - Y p ν)) 4 (slabVolume D.slab) ≤
      ENNReal.ofReal (CY*η*‖(θ : Space) - ν‖)) : RayExcess q D := by
  intro θ ν _
  have hη : 0 ≤ η := D.η_mem.1.le
  have h1 : ∀ᵐ p ∂slabVolume D.slab,
      ‖max (D.formLength p (D.chi θ p - D.chi ν p)^2 -
        q.Cexc*η*D.formLength p (D.chi θ p - D.chi ν p)) 0‖ ≤
          ‖size D.slab p (Y p θ - Y p ν) ^ 2‖ := by
    filter_upwards [slabVolume_carrier D.slab] with p hp
    rw [Real.norm_of_nonneg (le_max_right _ _),Real.norm_of_nonneg (sq_nonneg _)]
    exact excess_le (size_nonneg _ _) (size_nonneg _ _)
      (shear_increment_le D Y (hX p hp) (hT p hp) θ ν) (by nlinarith)
  refine (eLpNorm_mono_ae h1).trans ?_
  rw [square_norm_four fun p => size_nonneg _ _]
  refine (pow_le_pow_left' (hY θ ν) 2).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (CY*η*‖(θ : Space) - ν‖)^2 = CY^2 * (η^2*‖(θ : Space) - ν‖^2) := by ring
    _ ≤ q.Cexc * (η^2*‖(θ : Space) - ν‖^2) := mul_le_mul_of_nonneg_right hC' (by positivity)
    _ = _ := by ring

namespace AngularPrefix

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A} {P : AngularChoices p₀}

/-- The number `C_exc` for the coefficients of the two bounds of the split. -/
def excessConst (P : AngularChoices p₀) (CX CY : ℝ) : ℝ :=
  max 1 (max (4*CX + 12*P.physicalConst) (CY^2))

theorem one_le_excessConst (P : AngularChoices p₀) (CX CY : ℝ) : 1 ≤ excessConst P CX CY :=
  le_max_left _ _

/-- The scalar excess test on the buffer of a prefix. The trace part is bounded by the uniform
bound of τ. The fields Y are the residuals `Y°` of the localized split, so that `χ̂ - Y° = X°`. -/
theorem excess {S h η : ℝ} (D : AngularPrefix P S h η) (hh : h ≤ 1/(128*129)) {CX CY : ℝ}
    (h0 : 0 ≤ CY) (Y : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ)
    (hX : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ,
      PhaseSlab.size D.buffer.slab p (two (chiHat D.buffer.phase p θ) - Y p θ) ≤ CX*η)
    (hY : ∀ θ ν : Sphere, eLpNorm (fun p => PhaseSlab.size D.buffer.slab p (Y p θ - Y p ν))
      4 (slabVolume D.buffer.slab) ≤ ENNReal.ofReal (CY*η*‖(θ : Space) - ν‖)) :
    RayExcess (P.rayData (one_le_excessConst P CX CY)) (D.fixedInput hh) := by
  have hq : 1 ≤ excessConst P CX CY := one_le_excessConst P CX CY
  let I : FixedInput (P.rayData hq).toFixedChoices S η := D.fixedInput hh
  have k1 : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ,
      PhaseSlab.size I.slab p (two (chiHat I.phase p θ) - Y p θ) ≤ CX*η := hX
  have k2 : ∀ θ ν : Sphere, eLpNorm (fun p => PhaseSlab.size I.slab p (Y p θ - Y p ν)) 4
      (slabVolume I.slab) ≤ ENNReal.ofReal (CY*η*‖(θ : Space) - ν‖) := hY
  have k3 : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ,
      I.formLength p (tau I.phase p θ • (I.phase.jet p θ).gamma) ≤ 6*P.physicalConst*η := by
    intro p hp θ
    have h1 : |tau I.phase p θ| ≤ P.physicalConst*η := D.physical.tau_sup p hp θ
    have h2 : PhaseSlab.size I.slab p (two (I.phase.jet p θ).gamma) ≤ 6 :=
      I.toBufferSlab.gamma_size hp I.frame θ
    rw [BufferSlab.formLength,map_smul,size_smul]
    refine (mul_le_mul h1 h2 (size_nonneg _ _) ((abs_nonneg _).trans h1)).trans_eq ?_
    ring
  have k4 : 4*CX + 2*(6*P.physicalConst) ≤ (P.rayData hq).Cexc := by
    refine le_trans (le_of_eq ?_) ((le_max_left _ (CY^2)).trans (le_max_right 1 _))
    ring
  have k5 : CY^2 ≤ (P.rayData hq).Cexc := (le_max_right _ _).trans (le_max_right 1 _)
  exact excess_of_split (q := P.rayData hq) I Y h0 k4 k5 k1 k3 k2

end AngularPrefix
end Curvature.Optical.Buffer
