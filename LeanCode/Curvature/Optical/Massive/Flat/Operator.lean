import Curvature.Optical.Massive.Flat.Symbol

/-!
# The constant-coefficient shift and its inverse

The map is a sum of the actual first derivatives followed by the
constant block rows. The inverse has symbol `weight⁻² (M - i l)`.
The required integrability of its output follows from the same
frequency-wise norm identity at arbitrary real orders.
-/

open Filter MeasureTheory
open scoped ENNReal Real InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Flat

open Sharp (X)
open Sobolev

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    (D : Block W)

def operator (a l : ℝ) : Hs (a+1) 2 W →L[ℂ] Hs a 2 W :=
  (∑ i, matrix a (D.row i) ∘L derivative a i) +
    (Complex.I * l) • Hs.lower (show a ≤ a+1 by linarith)

theorem operator_apply (a l : ℝ) (u : Hs (a+1) 2 W) :
    operator D a l u = (∑ i, matrix a (D.row i) (derivative a i u)) +
      (Complex.I * l) • Hs.lower (show a ≤ a+1 by linarith) u := by
  simp only [operator, Fin.sum_univ_two, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply]

theorem operator_frequency (a l : ℝ) (u : Hs (a+1) 2 W) :
    (operator D a l u).frequency =ᵐ[volume] fun ξ => shifted D l ξ (u.frequency ξ) := by
  rw [operator_apply, Fin.sum_univ_two]
  refine (Hs.frequency_add _ _).trans ?_
  have h (i : Fin 2) := matrix_frequency (D.row i) (derivative a i u)
  have ha : a ≤ a + 1 := by linarith
  filter_upwards [Hs.frequency_add (matrix a (D.row 0) (derivative a 0 u))
      (matrix a (D.row 1) (derivative a 1 u)),
    Hs.frequency_smul (Complex.I * l) (Hs.lower ha u), Hs.frequency_lower ha u,
    h 0, h 1, derivative_frequency a 0 u, derivative_frequency a 1 u]
    with ξ hadd hsm hlo h0 h1 d0 d1
  simp only [Pi.add_apply, Pi.smul_apply, hadd, hsm, hlo, h0, h1, d0, d1, shifted_apply, M_rows,
    Fin.sum_univ_two]

def inverseSymbol (l : ℝ) (ξ : X) (v : W) : W :=
  (weight ξ ^ 2)⁻¹ • shifted D (-l) ξ v

variable {D} (h : D.Clifford) (a : ℝ) {l : ℝ} (hl : l = 1 ∨ l = -1)
include h hl

theorem inverse_left (ξ : X) (v : W) :
    inverseSymbol D l ξ (shifted D l ξ v) = v := by
  rw [inverseSymbol, shifted_mul h hl, inv_smul_smul₀ (pow_ne_zero 2 (weight_pos ξ).ne')]

theorem inverse_right (ξ : X) (v : W) :
    shifted D l ξ (inverseSymbol D l ξ v) = v := by
  have hn : -l = 1 ∨ -l = -1 := by rcases hl with rfl | rfl <;> simp
  have he := shifted_mul h hn ξ v
  rw [neg_neg] at he
  rw [inverseSymbol, (shifted D l ξ).map_smul_of_tower, he,
    inv_smul_smul₀ (pow_ne_zero 2 (weight_pos ξ).ne')]

theorem weighted_norm (ξ : X) (v : W) :
    ‖((weight ξ ^ a : ℝ) : ℂ) • shifted D l ξ v‖ = ‖((weight ξ ^ (a+1) : ℝ) : ℂ) • v‖ := by
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, shifted_norm h hl, Real.rpow_add_one (weight_pos ξ).ne',
    Real.norm_of_nonneg (Real.rpow_pos_of_pos (weight_pos ξ) _).le,
    Real.norm_of_nonneg (mul_pos (Real.rpow_pos_of_pos (weight_pos ξ) _) (weight_pos ξ)).le,
    mul_assoc]

theorem operator_norm (u : Hs (a+1) 2 W) : ‖operator D a l u‖ = ‖u‖ := by
  have he : ∀ᵐ ξ ∂volume, ‖(operator D a l u).stored ξ‖ = ‖u.stored ξ‖ := by
    filter_upwards [operator_frequency D a l u] with ξ hξ
    rw [← Hs.recover, ← Hs.recover u, hξ]
    exact weighted_norm h a hl ξ _
  change ‖(operator D a l u).stored‖ = ‖u.stored‖
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ hξ => hξ.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ hξ => hξ.ge))

theorem operator_onto (u : Hs a 2 W) :
    ∃ v : Hs (a+1) 2 W, operator D a l v = u := by
  have hw : Continuous (fun ξ : X => (weight ξ ^ 2)⁻¹) :=
    (continuous_weight.pow 2).inv₀ (fun ξ => pow_ne_zero 2 (weight_pos ξ).ne')
  let v : X → W := fun ξ => inverseSymbol D l ξ (u.frequency ξ)
  have hm : AEStronglyMeasurable v volume :=
    hw.aestronglyMeasurable.smul (shifted_measurable D (-l) u.measurable_frequency)
  have hb : MemLp (fun ξ => ((weight ξ ^ (a+1) : ℝ) : ℂ) • v ξ) 2 := by
    have hc := Complex.continuous_ofReal.comp (weight_pow_growth (V := X) (a+1)).1.continuous
    refine u.memLp_weighted.mono (hc.aestronglyMeasurable.smul hm) (.of_forall fun ξ => ?_)
    refine (weighted_norm h a hl ξ (v ξ)).symm.le.trans ?_
    dsimp only [v]
    rw [inverse_right h hl]
    exact le_rfl
  obtain ⟨f,hf,_⟩ := Hs.existsUnique_of_frequency (s := a+1) (h := v) hb
  refine ⟨f, Hs.frequency_ext ((operator_frequency D a l f).trans ?_)⟩
  filter_upwards [hf] with ξ hξ
  rw [hξ]
  exact inverse_right h hl ξ (u.frequency ξ)

/-- The signed shift of the constant coefficient expression at any real order. -/
def shift (h : D.Clifford) (a : ℝ) {l : ℝ} (hl : l = 1 ∨ l = -1) : Hs (a+1) 2 W ≃ₗᵢ[ℂ] Hs a 2 W :=
  LinearIsometryEquiv.ofSurjective
    (⟨(operator D a l).toLinearMap, operator_norm h a hl⟩ : Hs (a+1) 2 W →ₗᵢ[ℂ] Hs a 2 W)
    (operator_onto h a hl)

theorem shift_apply (u : Hs (a+1) 2 W) : shift h a hl u = operator D a l u := rfl

theorem shift_frequency (u : Hs (a+1) 2 W) :
    (shift h a hl u).frequency =ᵐ[volume] fun ξ => shifted D l ξ (u.frequency ξ) :=
  operator_frequency D a l u

theorem shift_symm_frequency (v : Hs a 2 W) :
    ((shift h a hl).symm v).frequency =ᵐ[volume] fun ξ => inverseSymbol D l ξ (v.frequency ξ) := by
  have he := shift_frequency h a hl ((shift h a hl).symm v)
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  filter_upwards [he] with ξ hξ
  rw [hξ, inverse_left h hl]

end Curvature.Optical.Massive.Flat
