import Curvature.Initial.ForcedStrip.FirstNormal.Gradient.Second

/-!
# Fourth norm of the projected gradient of the first lapse variation

For `st:initial-angular:W-bounds`, interpolate on each leaf before
integrating. A uniform second norm on the leaves and a second time
norm of order one give the fourth norm on the strip. The incoming
graph paths provide finite order-two sizes on every slice.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times)
open Norms (timeMeasure timeLp leafH mixedH leafLp stripLp components componentsH magnitude)
open Low (vectorSize)
open LapseMultipliers (vector vector_length)
open VectorTrace (regular_dP)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {φ : Ambient → ℝ} {s : ℝ}

private theorem square_norm {X : Type*} [MeasurableSpace X] (u : X → ℝ) (μ : Measure X) :
    eLpNorm (fun x => ‖u x‖ ^ 2) 2 μ = eLpNorm u 4 μ ^ 2 := by
  simpa only [Real.rpow_two,ENNReal.rpow_two,ENNReal.ofReal_ofNat,
    show (2:ℝ≥0∞) * 2 = 4 by norm_num] using
    eLpNorm_norm_rpow (μ := μ) (p := 2) u (by norm_num : (0:ℝ) < 2)

private theorem fourth_algebra {L X Y A : ℝ≥0∞} (hL : 1 ≤ L) (hx : X ≤ 12 * L * A)
    {Z : ℝ≥0∞} (hy : Y ≤ L * Z) {R : ℝ≥0∞} (hr : R^4 ≤ L * X^2 * Y^2) :
    R^2 ≤ 12 * L^3 * A * Z := by
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [← pow_mul]
  have hl : L ≤ L^2 := le_self_pow₀ hL (by decide)
  refine hr.trans ((mul_le_mul' (mul_le_mul' hl (pow_le_pow_left₀ zero_le hx 2))
    (pow_le_pow_left₀ zero_le hy 2)).trans_eq ?_)
  ring

include H

theorem gradient_leaf_four (hsmall : CL*ε ≤ 1/2) (d : Direction w) (hs : s ∈ times 2) :
    leafLp F g w s 4 (vectorSize g (F.dP g w (F.v w g d))) ^ 2 ≤
      12 * ENNReal.ofReal CL ^ 3 * F.A₁ w g d * leafH F w s 2 (F.v w g d) := by
  let v := F.v w g d
  let G := vector ∘ F.dP g w v
  have hv := H.inverse.regular_v H.ambient d
  have hg : Regular (F.S w) G := (regular_dP H hv).post vector.contDiff
  have hu : Leaf.SmoothRow F w s (Leaf.ofReal (components G)) := by
    intro i
    exact Leaf.smooth_of_regular ((hg.post (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).post
      Complex.ofRealCLM.contDiff) s
  have he := H.calculus.leaf.norms.smooth F g w s hs τ.vector hu
  have h₀ : leafLp F g w s 2 (vectorSize g (F.dP g w v)) ≤
      12 * ENNReal.ofReal CL * F.A₁ w g d :=
    (le_iSup₂_of_le s hs le_rfl).trans (gradient_sup_aux H hsmall d)
  have h₁ := gradient_one H hv hs
  obtain ⟨u,_,hr⟩ := H.finite.time w d
  have hh : leafH F w s 2 v < ⊤ := by
    rw [leafH,show v = F.v w g d from rfl,((hr s hs).lower (by norm_num : (2:ℝ) ≤ 3)).size_eq]
    exact enorm_lt_top
  have hm := (H.closure_finite d).1
  have hl : leafLp F g w s 2 (vectorSize g (F.dP g w v)) < ⊤ :=
    h₀.trans_lt (by finiteness)
  have ht := he.fourth_power
  rw [Leaf.lpRow_ofReal,Leaf.lpRow_ofReal,Leaf.hRow_ofReal,
    show magnitude g G = vectorSize g (F.dP g w v) from
      funext fun x => vector_length (H.ambient.data.positive x) _] at ht
  exact fourth_algebra (ENNReal.one_le_ofReal.mpr H.ambient.constant) h₀ h₁
    (ht hl (h₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh)))

theorem gradient_four (hsmall : CL*ε ≤ 1/2) (d : Direction w) :
    stripLp F g w 4 (vectorSize g (F.dP g w (F.v w g d))) ≤
      ENNReal.ofReal (gradientCost CL) * F.A₁ w g d := by
  let v := F.v w g d
  let f := vectorSize g (F.dP g w v)
  have hm := (H.closure_finite d).1
  have hc : ContinuousOn f (F.S w) := gradient_continuous H (H.inverse.regular_v H.ambient d)
  have hu : ∀ᵐ s ∂timeMeasure, leafLp F g w s 2 (fun x => ‖f x‖^2) ≤
      12 * ENNReal.ofReal CL ^ 3 * F.A₁ w g d * leafH F w s 2 v := by
    filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc]
      with s hs
    change eLpNorm (fun y => ‖F.pullScalar w f s y‖^2) 2 (F.chartArea g w s) ≤ _
    rw [square_norm]
    exact gradient_leaf_four H hsmall d hs
  have he := VectorTrace.Bulk.strip_of_leaf H (f := fun x => ‖f x‖^2) hsmall
    (hc.norm.pow 2) (by finiteness) hu
  rw [stripLp,square_norm] at he
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  refine he.trans ((mul_le_mul_right (A₁_two F g d) _).trans ?_)
  rw [gradientCost,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 24),
    ENNReal.ofReal_pow (zero_le_one.trans H.ambient.constant),ENNReal.ofReal_ofNat]
  have hl : 1 ≤ ENNReal.ofReal CL := ENNReal.one_le_ofReal.mpr H.ambient.constant
  calc
    _ = 24 * ENNReal.ofReal CL ^ 3 * (F.A₁ w g d)^2 := by ring
    _ ≤ 576 * ENNReal.ofReal CL ^ 4 * (F.A₁ w g d)^2 :=
      mul_le_mul_left (mul_le_mul' (by norm_num) (pow_le_pow_right₀ hl (by decide))) _
    _ = _ := by ring

end Curvature.Initial.ForcedStrip.FirstNormal
