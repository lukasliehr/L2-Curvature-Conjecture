import Curvature.Initial.RowFields.Basic
import Curvature.Initial.AuxiliaryMetric.Density
import Curvature.Initial.LapseCoefficients.Projection
import Curvature.Initial.SelectedLog.Hessian

/-!
# Uniform comparison of Cartesian and geometric rows

Apply the global metric hypotheses of the cap pair directly. The
directional Hessian is only tested with a tangent second argument.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowFields
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open StructuredSymbol (Pair)
open Rows (Side Kind Low High)
open Rows.Side Rows.Kind
open Sobolev (classicalGradient axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable (P : Pair)

theorem metric : Inversion.Metric P.G.g := ⟨P.metric_smooth,P.G.positive⟩

theorem lower (x v : Ambient) : ‖v‖ ≤ 2 * P.G.metric.length x v :=
  LapseCoefficients.euclidean (P.G.elliptic x) v

theorem upper (x v : Ambient) : P.G.metric.length x v ≤ 2 * ‖v‖ :=
  Real.sqrt_le_iff.mpr ⟨by positivity,((P.G.elliptic x v).2).trans
    (by nlinarith [sq_nonneg ‖v‖])⟩

theorem projection (w : Sphere) (x v : Ambient) :
    P.G.metric.length x ((P.G.phase w).project x v) ≤ P.G.metric.length x v :=
  le_of_sq_le_sq (SelectedLog.projection_sq (regular P) w x v) (Real.sqrt_nonneg _)

theorem unit (w : Sphere) (x : Ambient) : P.G.metric.length x (P.G.N w x) = 1 := by
  change √(P.G.metric.dot x _ _) = 1
  rw [P.G.unit,Real.sqrt_one]

theorem axis_le (x : Ambient) (i : Fin 3) : P.G.metric.length x (axis i) ≤ 2 :=
  (upper P x _).trans_eq (by rw [Sobolev.norm_axis,mul_one])

theorem projected_axis (w : Sphere) (x : Ambient) (i : Fin 3) :
    P.G.metric.length x ((P.G.phase w).project x (axis i)) ≤ 2 :=
  (projection P w x _).trans (axis_le P x i)

theorem to_volume {E : Type*} [NormedAddCommGroup E] (f : Ambient → E)
    {q : ℝ≥0∞} (hq : q = 2 ∨ q = 4) :
    eLpNorm f q volume ≤ 2 * eLpNorm f q P.G.volumeG := by
  rw [P.G.volume_eq]
  refine (AuxiliaryMetric.compare (metric P) P.G.elliptic f q).1.trans (mul_le_mul_left ?_ _)
  rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  refine ENNReal.ofReal_le_ofReal ?_
  conv_rhs => rw [← Real.rpow_one 2]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rcases hq with rfl|rfl <;> norm_num)

theorem convert_norm {E : Type*} [NormedAddCommGroup E] {f : Ambient → E}
    {q : ℝ≥0∞} (hq : q = 2 ∨ q = 4) {W : ℝ}
    (h : eLpNorm f q P.G.volumeG ≤ ENNReal.ofReal (P.C₁ * W)) :
    eLpNorm f q volume ≤ ENNReal.ofReal (2 * P.C₁ * W) := by
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  exact (to_volume P f hq).trans (mul_le_mul_right h _)

theorem nablaN (w : Sphere) :
    eLpNorm (P.G.nablaNLength w) 4 volume ≤ ENNReal.ofReal (2 * P.C₁ * P.ε) :=
  convert_norm P (Or.inr rfl) (le_add_self.trans (le_self_add.trans (P.g4 w)))

theorem gamma :
    eLpNorm (ForcedStrip.Low.symbolLength P.G.g) 4 volume ≤ ENNReal.ofReal (2 * P.C₁ * P.ε) :=
  convert_norm P (Or.inr rfl) (le_add_self.trans (P.g4 P.pair.left.center))

theorem grad_pair (f : Ambient → ℝ) (x v : Ambient) :
    |fderiv ℝ f x v| ≤ P.G.gradLength f x * P.G.metric.length x v := by
  rw [← P.G.metric.gradient_pair (mem_univ x)]
  exact ForcedStrip.VectorTrace.Elliptic.form_le (P.G.positive x) _ _

theorem real_nonneg (w : Sphere) (f : Ambient → ℝ) (x : Ambient) :
    0 ≤ (P.G.phase w).realSize f x := by
  obtain ⟨_,_,he,_⟩ := (P.G.phase w).real_attained (mem_univ x) f
  exact he ▸ norm_nonneg _

theorem hessian_le (w : Sphere) (f : Ambient → ℝ) (x v z : Ambient)
    (hz : z ∈ (P.G.phase w).plane x) :
    |P.G.metric.hess f x v z| ≤ (P.G.phase w).realSize f x *
      P.G.metric.length x v * P.G.metric.length x z := by
  have hn := real_nonneg P w f x
  by_cases hv : v = 0
  · subst v
    simpa only [map_zero,zero_apply,abs_zero] using
      (show 0 ≤ (P.G.phase w).realSize f x * P.G.metric.length x 0 *
        P.G.metric.length x z from mul_nonneg (mul_nonneg hn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  by_cases hw : z = 0
  · subst z
    rw [map_zero,abs_zero]
    exact mul_nonneg (mul_nonneg hn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have he (u : Ambient) (hu : u ≠ 0) : 0 < P.G.metric.length x u :=
    Real.sqrt_pos.mpr (P.G.metric.pos (mem_univ x) hu)
  have hh (u : Ambient) (hu : u ≠ 0) :
      P.G.metric.length x ((P.G.metric.length x u)⁻¹ • u) = 1 := by
    rw [Double.Metric.length,ForcedStrip.LapseMultipliers.length_smul (P.G.metric.positive x (mem_univ x)),
      abs_of_pos (inv_pos.mpr (he u hu))]
    exact inv_mul_cancel₀ (he u hu).ne'
  have hp := ((P.G.phase w).mem_plane (mem_univ x) z).mp hz
  obtain ⟨_,_,_,ha⟩ := (P.G.phase w).real_attained (mem_univ x) f
  have h := ha (_,_) ⟨hh v hv,hh z hw,by dsimp; rw [map_smul,smul_apply,hp,smul_zero]⟩
  simp only [map_smul,smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul,
    abs_of_pos (inv_pos.mpr (he v hv)),abs_of_pos (inv_pos.mpr (he z hw))] at h
  rw [inv_mul_le_iff₀ (he z hw),inv_mul_le_iff₀ (he v hv)] at h
  exact h.trans_eq (by ring)

end Curvature.Initial.RowFields
