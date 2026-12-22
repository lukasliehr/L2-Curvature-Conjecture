import Curvature.Sharp.IntegratedDerivative.Projection

/-!
# The sharp derivative product

Theorem `sc:sharp:integrated-derivative`. Sum the three-frequency
envelope in the space of continuous paths. The same negative Sobolev
class identifies this sum with the L¹ primitive at every time. The
series of projected path norms is the extended slab Besov norm.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Sharp.IntegratedDerivative
open Sobolev (L2Class)
open ProductEnvelope (constant constant_pos)

variable {T : ℝ} (C : Cutoff) (u w : Energy T ℂ)

def cost : ℝ := 3 * constant 1 * (3+2*√2)^2 * 35 * 35

theorem cost_pos : 0 < cost := by
  have := constant_pos 1
  unfold cost
  positivity

theorem sum_bound :
    (∑' k, ‖path C k u w‖ₑ) ≤ ENNReal.ofReal cost * ENNReal.ofReal u.E * ENNReal.ofReal w.E := by
  have hs := envelope_sum (u.N_finite C) (w.N_finite C)
  have he := hs.1.trans_le hs.2.1
  simp only [ENNReal.tsum_prod',envelopeKernel_sum] at he
  have h := he.trans (mul_le_mul' (mul_le_mul_right (u.N_ellTwo C) _) (w.N_ellTwo C))
  refine (ENNReal.tsum_le_tsum (fun k => path_bound C k u w)).trans ?_
  have hterm (k l m : ℕ) :
      3 * DerivativeEnvelope.rate k l m * u.N C l * w.N C m =
      (3 * ENNReal.ofReal (constant 1)) * (envelopeKernel ((k:ℤ)-l) *
        envelopeKernel ((k:ℤ)-m) * u.N C l * w.N C m) := by
    unfold DerivativeEnvelope.rate
    ring
  simp_rw [hterm]
  simp_rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right h _).trans_eq ?_
  have hc := constant_pos 1
  rw [cost,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity)]
  simp only [ENNReal.ofReal_ofNat]
  ring

theorem summable : Summable (fun k => ‖path C k u w‖) :=
  tsum_enorm_ne_top_iff_summable_norm.mp ((sum_bound C u w).trans_lt (by finiteness)).ne

def total : Path T := ∑' k, path C k u w

theorem total_sum : HasSum (fun k => path C k u w) (total C u w) :=
  (summable C u w).of_norm.hasSum

theorem total_image (t : Icc 0 T) : l2 ℂ (total C u w t) = l1 ℂ (G u w t) := by
  let L : Path T →L[ℂ] H (-2) ℂ := l2 ℂ ∘L ContinuousMap.evalCLM ℂ t
  exact (L.hasSum (total_sum C u w)).unique (l2_block_hasSum C (l1 ℂ (G u w t)))

theorem total_ae (t : Icc 0 T) :
    ⇑(total C u w t) =ᵐ[volume] G u w t := by
  have he := (sum_injective (f := 0) (g := total C u w t) (f' := G u w t) (g' := 0)).mp
    (by simpa using total_image C u w t)
  filter_upwards [he,Lp.coeFn_zero ℂ 1 (volume : Measure X),
    Lp.coeFn_zero ℂ 2 (volume : Measure X)] with x hx h1 h2
  simpa only [Pi.add_apply,h1,h2,Pi.zero_apply,zero_add,add_zero] using hx

theorem total_primitive (t : Icc 0 T) :
    ⇑(total C u w t) =ᵐ[volume] fun x => primitive T (u.dt * w.v) (t.val,x) :=
  (total_ae C u w t).trans (G_ae u w t.property)

theorem project_total (k : ℕ) : projectPath C k (total C u w) = path C k u w := by
  apply ContinuousMap.ext
  intro t
  change project C k (total C u w t) = block C k (l1 ℂ (G u w t))
  rw [← block_l2_input,total_image]

theorem total_B : B C (pathData (total C u w)) = ∑' k, ‖path C k u w‖ₑ := by
  rw [pathData_B C u.pos]
  simp_rw [project_total]

theorem integrated_derivative :
    ContinuousOn (G u w) (Icc 0 T) ∧
    (∀ t : Icc 0 T, ⇑(total C u w t) =ᵐ[volume] G u w t ∧
      ⇑(total C u w t) =ᵐ[volume] fun x => primitive T (u.dt * w.v) (t.val,x)) ∧
    Summable (fun k => ‖path C k u w‖) ∧ HasSum (fun k => path C k u w) (total C u w) ∧
    B C (pathData (total C u w)) ≤ ENNReal.ofReal cost * ENNReal.ofReal u.E *
      ENNReal.ofReal w.E :=
  ⟨G_continuous u w,fun t => ⟨total_ae C u w t,total_primitive C u w t⟩,
    summable C u w,total_sum C u w,(total_B C u w).trans_le (sum_bound C u w)⟩

end Curvature.Sharp.IntegratedDerivative
