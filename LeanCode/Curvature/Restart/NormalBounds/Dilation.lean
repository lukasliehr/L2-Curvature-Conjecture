import Curvature.Restart.NormalBounds.Dilation.First

/-!
# Transport of the uniform normal estimates to the original end

Lemma 133.16, Step 3. The only loss in the zeroth order L²
terms is the factor √R for the lapse differential. The full
pointwise bounds use the same common sequence as the atlas.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.NormalBounds

open Harmonic (metricMatrix)
open ClassicalLapse (Ω EndData InitialCharts arrayConstant chartArray)
open Extension.Classical (Wnorm MemW classicalPartial MatArray entries)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Dilation

theorem Dilation.Scaled.base {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : X → E} {j : ℕ} {R : ℝ} (hu : Scaled R j u v) (hr : 1 ≤ R) (hj : 1 ≤ j) :
    lp (exterior (2*R)) u 2 ≤ ENNReal.ofReal (√R) * Wnorm (exterior 2) 0 2 v :=
  (hu.lp_bound (zero_lt_one.trans_le hr)).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (factor_ge hr hj)) (zero_le_W _ _ _))

namespace ChartBound

variable {d : MaximalData} {H : EndData d}
    {g k : BilinearField I d.M} {n : d.M → ℝ} {U : ℕ → ℝ}
    (C : InitialCharts H) (h : ChartBound C.A g k n U)
include h

theorem pointwise_zero {x : X} (hx : x ∈ exterior (2*H.R)) :
    (Exterior.u (metricMatrix H.Φ g) (metricMatrix H.Φ k) +
      Exterior.v (n ∘ H.Φ.symm)) x ≤ arrayConstant * U 2 := by
  have he := h.pointwise_dilate C 0 hx
  rw [h.length_eq C hx]
  simpa only [D,Harmonic.LimitNotation.classicalArray_zero,Nat.cast_zero,zero_div,
    Real.rpow_zero,one_mul] using he

theorem size_dilate :
    let G := metricMatrix H.Φ g
    let K := metricMatrix H.Φ k
    let L := n ∘ H.Φ.symm
    let V := exterior (2*H.R)
    lp V (Exterior.u G K + Exterior.v L) 2 + lp V (Exterior.u G K + Exterior.v L) ⊤ ≤
      ENNReal.ofReal (1 + √H.R * U 0 + 3*arrayConstant*U 2) := by
  intro G K L V
  let F := classicalGradient (chartArray H.Φ g)
  let P := chartArray H.Φ k
  let Q := classicalGradient L
  have hF := scaled_first C h
  have hP := scaled_form C k
  have hQ := scaled_df C h
  have hf : AEStronglyMeasurable F (vol V) :=
    (hF.smooth H.pos (h.first_smooth 0)).continuousOn.aestronglyMeasurable V.isOpen.measurableSet
  have hp : AEStronglyMeasurable P (vol V) :=
    (hP.smooth H.pos (h.smooth 0).2.1).continuousOn.aestronglyMeasurable V.isOpen.measurableSet
  have hq : AEStronglyMeasurable Q (vol V) :=
    (hQ.smooth H.pos (h.df_smooth 0)).continuousOn.aestronglyMeasurable V.isOpen.measurableSet
  have he : (Exterior.u G K + Exterior.v L) =ᵐ[vol V]
      (fun x => ‖F x‖) + (fun x => ‖P x‖) + (fun x => ‖Q x‖) :=
    (ae_restrict_mem V.isOpen.measurableSet).mono fun _ hx => h.length_eq C hx
  have hf' : eLpNorm F 2 (vol V) ≤ ENNReal.ofReal (√H.R) * Wnorm (exterior 2) 0 2
      (C.A.first g 0) := hF.base H.radius (by decide)
  have hp' : eLpNorm P 2 (vol V) ≤ ENNReal.ofReal (√H.R) * Wnorm (exterior 2) 0 2
      (C.A.form k 0) := hP.base H.radius (by decide)
  have hq' : eLpNorm Q 2 (vol V) ≤ ENNReal.ofReal (√H.R) * Wnorm (exterior 2) 0 2
      (C.A.df n 0) := hQ.base H.radius le_rfl
  have hl : lp V (Exterior.u G K + Exterior.v L) 2 ≤ ENNReal.ofReal (√H.R * U 0) := by
    have hh := (eLpNorm_add_le (hf.norm.add hp.norm) hq.norm
      (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add
        (eLpNorm_add_le hf.norm hp.norm (by norm_num)) le_rfl)
    rw [eLpNorm_norm,eLpNorm_norm,eLpNorm_norm] at hh
    rw [lp,eLpNorm_congr_ae he,ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine hh.trans ((add_le_add (add_le_add hf' hp') hq').trans ?_)
    rw [← mul_add,← mul_add]
    exact mul_le_mul_right (h.size 0 0) _
  have ht : lp V (Exterior.u G K + Exterior.v L) ⊤ ≤ ENNReal.ofReal (arrayConstant * U 2) := by
    rw [lp,eLpNorm_exponent_top]
    refine eLpNormEssSup_le_of_ae_enorm_bound ?_
    filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with x hx
    rw [← ofReal_norm,Real.norm_of_nonneg (by simp only [Pi.add_apply,Exterior.u,Exterior.v]; positivity)]
    exact ENNReal.ofReal_le_ofReal (h.pointwise_zero C hx)
  have hc : 0 ≤ arrayConstant * U 2 :=
    mul_nonneg (zero_le_one.trans ClassicalLapse.one_le_arrayConstant) (h.nonneg 2)
  refine (add_le_add hl ht).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg _) (h.nonneg 0)) hc]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end ChartBound
end Curvature.Restart.NormalBounds
