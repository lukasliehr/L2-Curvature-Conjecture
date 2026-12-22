import Curvature.Exterior.Normalized.Fields
import Curvature.Exterior.WaveFormula.Regular

/-!
# Finite contractions in the wave coefficient

For `st:fd094-2:wave-jets`, the trace only uses the position slots of
the parameter derivative. The connection trace uses one inverse metric,
one derivative of the metric and one normal. All maps are fixed before
the metric, radius and angular chart are chosen.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.WaveJets

open Angular (Space)
open Einstein (Mat)
open RoundJets (W)
open RicciCoordinates (coord form)
open Sobolev (axis)
open Optical.PositiveMaps (operator)
open Optical.JetProducts (jet nonneg)

set_option synthInstance.maxSize 3072

abbrev MetricDerivative := Chart.Lin Space (Mat 3)

def trace : (W →L[ℝ] Space) →L[ℝ] ℝ :=
  ∑ i, (EuclideanSpace.proj i).comp
    (ContinuousLinearMap.apply ℝ Space (WithLp.toLp 2 (axis i,0) : W))

theorem trace_apply (A : W →L[ℝ] Space) :
    trace A = ∑ i, A (WithLp.toLp 2 (axis i,0)) i := by
  rw [trace,sum_apply]
  rfl

def entry (i j k : Fin 3) : MetricDerivative →L[ℝ] ℝ :=
  (coord j k).comp (ContinuousLinearMap.apply ℝ (Mat 3) (axis i))

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private def contract (f : Fin 3 → Fin 3 → E →L[ℝ] ℝ)
    (g : Fin 3 → Fin 3 → Fin 3 → F →L[ℝ] ℝ) : E →L[ℝ] F →L[ℝ] Space :=
  ∑ i, ∑ j, (1/2:ℝ) • ∑ l, (f i l).smulRight
    ((g i j l + g j i l - g l i j).smulRight (axis j))

private theorem contract_apply (f : Fin 3 → Fin 3 → E →L[ℝ] ℝ)
    (g : Fin 3 → Fin 3 → Fin 3 → F →L[ℝ] ℝ) (A : E) (H : F) (V : Space) :
    ⟪contract f g A H, V⟫ =
      ∑ i, ∑ j, ((1/2:ℝ) * ∑ l, f i l A * (g i j l H + g j i l H - g l i j H)) * V j := by
  simp only [contract, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    sum_inner, real_inner_smul_left, Sobolev.axis, EuclideanSpace.inner_single_left,
    map_one, one_mul, add_apply, sub_apply, mul_assoc, Finset.sum_mul]

end

def connection : Chart.Lin (Mat 3) (Chart.Lin MetricDerivative Space) :=
  contract (E := Mat 3) (F := MetricDerivative) coord entry

theorem connection_apply (A : Mat 3) (H : MetricDerivative) (V : Space) :
    ⟪connection A H, V⟫ =
      ∑ i, ∑ j, RicciCoordinates.G A (fun l => H (axis l)) i i j * V j :=
  contract_apply (E := Mat 3) (F := MetricDerivative) coord entry A H V

/-- All four terms of the formula, with the two coordinate derivatives
already converted to the scaled variables. -/
def expression (R : ℝ) (r : W → ℝ) (n : W → Space) (A : W → Mat 3)
    (H : W → MetricDerivative) (D : W → W →L[ℝ] Space) (K : W → Mat 3) (w : W) : ℝ :=
  -r w * (R⁻¹ * (trace (D w) + ⟪connection (A w) (H w), n w⟫) +
    ⟪operator (K w) (n w), n w⟫)

section Products

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : W} {m : ℕ} {a b c : ℝ}

theorem linear {f : W → E} (Q : E →L[ℝ] F) (hf : ContDiffAt ℝ ∞ f w)
    (h : jet m f w ≤ a) : jet m (Q ∘ f) w ≤ ‖Q‖ * a := by
  refine Optical.JetProducts.jet_le fun j hj => ?_
  exact (Q.norm_iteratedFDeriv_comp_left hf (Graph.JetBound.finite j)).trans
    (mul_le_mul_of_nonneg_left ((Optical.JetProducts.term hj).trans h) (norm_nonneg _))

theorem trilinear {f : W → E} {g : W → F} {v : W → Space}
    (Q : E →L[ℝ] F →L[ℝ] Space) (hf : ContDiffAt ℝ ∞ f w)
    (hg : ContDiffAt ℝ ∞ g w) (hv : ContDiffAt ℝ ∞ v w)
    (ha : jet m f w ≤ a) (hb : jet m g w ≤ b) (hc : jet m v w ≤ c) :
    jet m (fun y => ⟪Q (f y) (g y), v y⟫) w ≤ 2^m * (2^m * ‖Q‖ * a * b) * c := by
  let T : Space →L[ℝ] Space →L[ℝ] ℝ := innerSL ℝ
  have ht : ‖T‖ ≤ 1 :=
    T.opNorm_le_bound₂ zero_le_one fun u x => (abs_real_inner_le_norm u x).trans_eq (by rw [one_mul])
  have ha' := nonneg.trans ha
  have hb' := nonneg.trans hb
  have hu := (Q.contDiff.contDiffAt.comp w hf).clm_apply hg
  have hj := (Optical.JetProducts.bilinear Q hf hg m).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) hb nonneg (by positivity))
  exact (Optical.JetProducts.bilinear T hu hv m).trans
    (mul_le_mul (mul_le_mul (mul_le_of_le_one_right (by positivity) ht) hj nonneg
      (by positivity)) hc nonneg (by positivity))

theorem negative_product {f g : W → ℝ} (hf : ContDiffAt ℝ ∞ f w)
    (hg : ContDiffAt ℝ ∞ g w) (ha : jet m f w ≤ a) (hb : jet m g w ≤ b) :
    jet m (fun y => -f y * g y) w ≤ 2^m * a * b := by
  let T := -ContinuousLinearMap.mul ℝ ℝ
  have ht : ‖T‖ ≤ 1 := by
    apply T.opNorm_le_bound₂ zero_le_one
    intro x y
    change ‖-(x*y)‖ ≤ _
    rw [norm_neg,norm_mul,one_mul]
  have ha' := nonneg.trans ha
  simp only [neg_mul]
  exact (Optical.JetProducts.bilinear T hf hg m).trans
    (mul_le_mul (mul_le_mul (mul_le_of_le_one_right (by positivity) ht) ha nonneg
      (by positivity)) hb nonneg (by positivity))

theorem scale {f : W → ℝ} {R : ℝ} (hr : 0 < R) (hf : ContDiffAt ℝ ∞ f w)
    (ha : jet m f w ≤ a) : jet m (fun y => R⁻¹ * f y) w ≤ R⁻¹ * a := by
  let T : ℝ →L[ℝ] ℝ := R⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have ht : ‖T‖ ≤ R⁻¹ := by
    unfold T
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_id_le)
  exact (linear T hf ha).trans (mul_le_mul_of_nonneg_right ht (nonneg.trans ha))

end Products

end Curvature.Exterior.WaveJets
