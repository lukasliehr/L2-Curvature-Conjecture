import Curvature.Initial.NearSupply
import Curvature.Initial.PacketInput
import Curvature.Initial.ScalarPackets.Tests

/-!
# Changing the paired measure and restoring the profile scale

The density is carried by the second symbol. The scalar estimate
also covers the unit profile without any division by a size of a
differentiated field.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.FarTransfer
open Angular (Sphere Space)
open StructuredSymbol (Pair)
open PacketInput (Parameters Input)
open ScalarAssembly (rho pair K₁)
open RowDecomposition (ratio size traceSize bulkSize)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

theorem measure {P : Parameters} {ε V : ℝ} (D : Input P ε)
    {U U' H H' : Space → ℂ} (ha : U = V • H)
    (hb : ∀ x, (rho D.g x : ℂ) * U' x = (V:ℂ) * H' x) :
    ‖pair U U'‖ = V^2 * ‖DiagonalCaps.pairing D.geometry H H'‖ := by
  have hm : Measurable (fun x => ENNReal.ofReal (rho D.g x)) :=
    D.graph.metric.smooth.continuous.matrix_det.sqrt.measurable.inv.ennreal_ofReal
  have he : pair U U' = (V:ℂ)^2 * DiagonalCaps.pairing D.geometry H H' := by
    rw [pair,← D.phase.volume_eq,integral_withDensity_eq_integral_toReal_smul hm
      (.of_forall fun _ => ENNReal.ofReal_lt_top),DiagonalCaps.pairing,D.volume_eq,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    have hh := congrArg star (hb x)
    simp only [star_mul,Complex.star_def,Complex.conj_ofReal] at hh
    have hn : 0 ≤ rho D.g x := inv_nonneg.mpr (Real.sqrt_nonneg _)
    rw [ha,Pi.smul_apply,RCLike.inner_apply,ENNReal.toReal_ofReal hn]
    simp only [Complex.real_smul,Complex.star_def]
    linear_combination (V:ℂ) * H x * hh
  rw [he,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

private theorem budget {d e v f : ℝ} (hd : 0 < d) (he : 0 < e)
    (hv : v ∈ Icc e 1) (hf : f = d * e / v + e*d) :
    v^2 * (d*f + f^2) ≤ 6*d^2*v*e := by
  have hp := he.trans_le hv.1
  have h₀ : 0 ≤ f := by rw [hf]; positivity
  have h₁ : v*f ≤ 2*d*e := by
    rw [hf,mul_add,mul_div_cancel₀ _ hp.ne']
    linarith only [mul_le_of_le_one_left (mul_pos he hd).le hv.2]
  have h₂ : (v*f)^2 ≤ (2*d*e)^2 := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_pos hp hd).le
  have h₄ := mul_le_mul_of_nonneg_left hv.1 (show 0 ≤ d^2 * e by positivity)
  linarith only [h₂,h₃,h₄]

theorem factor {P : Pair} {V Cn : ℝ} (h : P.E = P.D * P.ε / V)
    (hv : V ∈ Icc P.ε 1) (hc : 1 ≤ Cn) :
    V^2 * Cn * NearSupply.factor P ≤ 12 * Cn * P.D^2 * V * P.ε * K₁ P.caps.Λ P.d := by
  have hl := P.caps.Λ_pos
  have hd := P.d_pos
  have he := P.ε_pos
  have hV := he.trans_le hv.1
  have hD := zero_lt_one.trans_le P.size
  have hf : 0 ≤ size P := add_nonneg P.nonneg (mul_pos he hD).le
  have hb : 0 ≤ bulkSize P := add_nonneg (mul_nonneg hD.le hf) (sq_nonneg _)
  have ht := budget (f := size P) hD he hv (congrArg (· + P.ε * P.D) h)
  have hm : bulkSize P * √(ratio P) + traceSize P ≤
      2 * bulkSize P * (√(ratio P) + P.d) := by
    have h₁ := mul_le_mul_of_nonneg_left (show √(ratio P) ≤ √(ratio P) + P.d from
      le_add_of_nonneg_right hd.le) hb
    have h₂ : traceSize P ≤ bulkSize P * (√(ratio P) + P.d) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hD.le hf)) (by positivity)
    linarith only [h₁,h₂]
  have hk : K₁ P.caps.Λ P.d =
      P.caps.Λ⁻¹ * P.d⁻¹^2 * (√(ratio P) + P.d) := by
    rw [K₁,Real.rpow_neg hl.le,← Real.sqrt_eq_rpow,inv_pow]
    rfl
  rw [hk,NearSupply.factor]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ P.caps.Λ⁻¹ * P.d⁻¹^2)) (by positivity : 0 ≤ V^2 * Cn)).trans ?_
  change V^2 * bulkSize P ≤ _ at ht
  have hs := mul_le_mul_of_nonneg_right ht
    (by positivity : 0 ≤ 2 * Cn * (P.caps.Λ⁻¹ * P.d⁻¹^2) * (√(ratio P) + P.d))
  linarith only [hs]

end Curvature.Initial.FarTransfer
