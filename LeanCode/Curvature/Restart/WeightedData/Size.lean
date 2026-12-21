import Curvature.Restart.WeightedData.Integrable
import Curvature.Restart.WeightedExterior.Integral

/-!
# Weighted derivative norms controlled by compact energy

In Step 1 of Lemma 133.15 keep the factor two in the definition
of H. The resulting comparison uses the constant twelve before
any ellipticity losses.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


variable {R A : ℝ} {g k : X → Mat} {m : X → ℝ} {x : X}

theorem sizeSq_nonneg (R : ℝ) (g k : X → Mat) (m : X → ℝ) : 0 ≤ sizeSq R g k m :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Wsq_nonneg ..)

theorem Z_bound (hg : ContDiffOn ℝ ∞ g (exterior R)) (hk : ContDiffOn ℝ ∞ k (exterior R))
    (hm : Multiplier R A m) :
    (Z g k m R).toReal ^ 2 ≤ 12 * (1 + sizeSq R g k m) := by
  let G (x : X) := m x * ‖D 2 g x‖
  let K' (x : X) := m x * ‖D 1 k x‖
  let μ := vol (exterior R)
  have hg' : MemLp G 2 μ := hm.product_mem (D_continuous hg 2).norm 2
  have hk' : MemLp K' 2 μ := hm.product_mem (D_continuous hk 1).norm 2
  have hl : ∀ᵐ x ∂μ, K' x ^ 2 + (4:ℝ)⁻¹ * G x ^ 2 ≤ ζ m x ^ 2 * Wsq g k x := by
    filter_upwards [ae_restrict_mem (exterior R).isOpen.measurableSet] with x hx
    unfold G K'
    rw [weighted_split,D_H hg hx,D_K hk hx]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg _) (Usq_nonneg ..)))
    ring
  have hb := integral_mono_ae (hk'.integrable_sq.add (hg'.integrable_sq.const_mul (4:ℝ)⁻¹))
    (integrable_sizeSq hg hk hm) hl
  simp only [Pi.add_apply] at hb
  erw [integral_add hk'.integrable_sq (hg'.integrable_sq.const_mul (4:ℝ)⁻¹),
    integral_const_mul,← square_real hg',← square_real hk'] at hb
  have he : Z g k m R = 1 + lp (exterior R) G 2 + lp (exterior R) K' 2 := by
    unfold Z lp
    refine congrArg₂ (· + ·) (congrArg (1 + ·) (eLpNorm_congr_norm_ae ?_)) (eLpNorm_congr_norm_ae ?_)
    · exact .of_forall fun x => by unfold G; rw [norm_smul,norm_mul,norm_norm]
    · exact .of_forall fun x => by unfold K'; rw [norm_smul,norm_mul,norm_norm]
  have hg'' : lp (exterior R) G 2 < ⊤ := hg'.2
  have hk'' : lp (exterior R) K' 2 < ⊤ := hk'.2
  rw [he,ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hg''.ne⟩) hk''.ne,
    ENNReal.toReal_add ENNReal.one_ne_top hg''.ne,ENNReal.toReal_one]
  change _ ≤ sizeSq R g k m at hb
  generalize (lp (exterior R) G 2).toReal = a at *
  generalize (lp (exterior R) K' 2).toReal = c at *
  nlinarith only [hb,sq_nonneg (a-c),sq_nonneg (a-1),sq_nonneg (c-1),sq_nonneg c]

end Curvature.Restart.Exterior
