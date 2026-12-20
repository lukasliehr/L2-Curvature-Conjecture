import Curvature.Harmonic.FixedChart.Basic

/-!
# Strong control of first derivatives on a common chart

For `sc:harmonic:strong-fixed-chart`, interpolation on the same ball
gives L² Cauchy gradients from L² Cauchy metrics and the uniform H²
bound. The L⁶ estimate for the gradient and Hölder then give L⁴ control.
-/

open Filter MeasureTheory Metric
open scoped ENNReal Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.FixedChart
open Sobolev Extension.Ball.Density RicciCoordinates
open Sobolev.Ball (region size Q Q_le_sum)

variable {c : Point} {r : ℝ} {g : ℕ → MetricField}

/-- The differences carry the differences of the two ordered weak arrays. -/
theorem BoundedH₂.difference (h : BoundedH₂ c r g) (i j : ℕ) :
    OrderedData (region c r) 2 2 (g i - g j) (D₁ (g i) - D₁ (g j))
      (D₂ (g i) - D₂ (g j)) := by
  have hi := h.data i
  have hj := h.data j
  refine ⟨hi.value.sub hj.value,hi.first.sub hj.first,hi.second.sub hj.second,?_,?_⟩
  · intro hm
    refine ⟨(hi.gradient hm).1.sub (hj.gradient hm).1,fun a => ?_⟩
    simpa only [Pi.sub_def, PiLp.sub_apply, sub_eq_add_neg, neg_one_smul] using!
      ((hi.gradient hm).2 a).add (((hj.gradient hm).2 a).smul (-1))
  · intro hm a b
    simpa only [Pi.sub_def, PiLp.sub_apply, sub_eq_add_neg, neg_one_smul] using!
      (hi.hessian hm a b).add ((hj.hessian hm a b).smul (-1))

private theorem BoundedH₂.difference_bound (h : BoundedH₂ c r g) :
    ∃ B : ℝ, ∀ i j : ℕ, Q (region c r) 2 (g i - g j) (D₁ (g i) - D₁ (g j))
      (D₂ (g i) - D₂ (g j)) ≤ B := by
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨(C+C).toReal,fun i j => (Q_le_sum (h.difference i j)).trans ?_⟩
  apply ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hC,hC⟩).ne
  apply le_trans _ (add_le_add (hb i) (hb j))
  simp only [orderedSize, if_pos (by decide : 1 ≤ 2), if_pos le_rfl]
  rw [add_add_add_comm (eLpNorm (g i) _ _ + _), add_add_add_comm (eLpNorm (g i) _ _)]
  have hp : (1:ℝ≥0∞) ≤ 2 := by norm_num
  exact add_le_add (add_le_add (eLpNorm_sub_le (h.data i).value.1 (h.data j).value.1 hp)
    (eLpNorm_sub_le (h.data i).first.1 (h.data j).first.1 hp))
    (eLpNorm_sub_le (h.data i).second.1 (h.data j).second.1 hp)

private theorem local_of_mem {E : Type*} [NormedAddCommGroup E] {u : Point → E}
    (hu : MemLp u 2 (measure c r)) : LocallyIntegrableOn u (ball c r) volume := by
  letI : IsFiniteMeasure (measure c r) :=
    ⟨by rw [measure, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact IntegrableOn.locallyIntegrableOn (hu.integrable (by norm_num))

/-- Regard the Hessian as the first weak gradient of the gradient,
without estimating components separately. -/
theorem BoundedH₂.six (h : BoundedH₂ c r g) (hr : 0 < r) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n,
      MemLp (D₁ (g n)) 6 (measure c r) ∧ eLpNorm (D₁ (g n)) 6 (measure c r) ≤ C := by
  letI := InteriorHessian.frobeniusInner 3
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨ENNReal.ofReal (S₃ * Sobolev.Ball.B r * C.toReal), ENNReal.ofReal_lt_top, fun n => ?_⟩
  have hn := h.data n
  have hw := (Elliptic.weak_hessian_eq (hn.gradient (by decide))
    (local_of_mem hn.first) (local_of_mem hn.second)).mp (hn.hessian le_rfl)
  have hG : OrderedData (region c r) 1 2 (D₁ (g n)) (D₂ (g n)) 0 :=
    ⟨hn.first,hn.second,MemLp.zero,fun _ => hw,fun he => by omega⟩
  obtain ⟨hm,he⟩ := Sobolev.Ball.six hr hG
  refine ⟨hm,he.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    ((Q_le_sum hG).trans (ENNReal.toReal_mono hC.ne ?_))
    (mul_pos S₃_pos (Sobolev.Ball.B_pos hr)).le))⟩
  apply le_trans _ (hb n)
  simp only [orderedSize, if_pos (by decide : 1 ≤ 2), if_pos le_rfl,
    if_neg (by decide : ¬2 ≤ 1), add_zero, add_assoc]
  exact le_add_left le_rfl

theorem BoundedH₂.first_two (h : BoundedH₂ c r g) (hr : 0 < r)
    (hc : CauchyIn (measure c r) 2 g) :
    CauchyIn (measure c r) 2 (fun n => D₁ (g n)) := by
  letI := InteriorHessian.frobeniusInner 3
  obtain ⟨B,hB⟩ := h.difference_bound
  refine ⟨fun n => (h.data n).first,?_⟩
  apply (ENNReal.tendsto_toReal_zero_iff fun ij : ℕ × ℕ =>
    ((h.data ij.1).first.sub (h.data ij.2).first).2.ne).mp
  have ht := (ENNReal.tendsto_toReal_zero_iff fun ij : ℕ × ℕ =>
    ((hc.mem ij.1).sub (hc.mem ij.2)).2.ne).mpr hc.tendsto
  have hs := (ht.sqrt.const_mul (Real.sqrt (Sobolev.Ball.M₀ * Sobolev.Ball.A r))).mul_const
    (Real.sqrt B)
  rw [Real.sqrt_zero, mul_zero, zero_mul] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ => ENNReal.toReal_nonneg)
  intro ij
  have hi := Sobolev.Ball.interpolation hr (h.difference ij.1 ij.2)
  exact (Sobolev.Ball.gradient_le_Q le_rfl).trans (hi.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (hB _ _)) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))

private theorem fourth_power_le {E : Type*} [NormedAddCommGroup E] {μ : Measure Point}
    {f : Point → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 4 μ ^ 4 ≤ eLpNorm f 2 μ * eLpNorm f 6 μ ^ 3 := by
  have h₃ := eLpNorm_norm_rpow (μ := μ) (p := 2) f (by norm_num : (0:ℝ) < 3)
  have h₄ := eLpNorm_norm_rpow (μ := μ) (p := 1) f (by norm_num : (0:ℝ) < 4)
  norm_num [Real.rpow_ofNat, ENNReal.rpow_ofNat] at h₃ h₄
  have he : (fun x => ‖f x‖ ^ 4) = (fun x => ‖f x‖) • (fun x => ‖f x‖ ^ 3) := by
    funext x
    exact pow_succ' _ 3
  rw [← h₄, ← h₃, he, ← eLpNorm_norm f]
  exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) (hf.norm.pow 3) hf.norm

/-- Uniform L⁶ control makes the L² Cauchy criterion sufficient in L⁴. -/
theorem CauchyIn.four {E : Type*} [NormedAddCommGroup E] {μ : Measure Point}
    {f : ℕ → Point → E} (hc : CauchyIn μ 2 f)
    {C : ℝ≥0∞} (hC : C < ⊤) (hs : ∀ n, MemLp (f n) 6 μ ∧ eLpNorm (f n) 6 μ ≤ C) :
    CauchyIn μ 4 f := by
  refine ⟨fun n => ⟨(hc.mem n).1,?_⟩,?_⟩
  · have hh := (fourth_power_le (hc.mem n).1).trans_lt
      (ENNReal.mul_lt_top (hc.mem n).2 (ENNReal.pow_ne_top (hs n).1.2.ne).lt_top)
    by_contra! htop
    simp [top_unique htop] at hh
  have hs' : ∀ ij : ℕ × ℕ, eLpNorm (f ij.1 - f ij.2) 6 μ ≤ C+C :=
    fun ij => (eLpNorm_sub_le (hs ij.1).1.1 (hs ij.2).1.1 (by norm_num)).trans
      (add_le_add (hs ij.1).2 (hs ij.2).2)
  have ht := ENNReal.Tendsto.mul_const (b := (C+C) ^ 3) hc.tendsto
    (.inr (ENNReal.pow_ne_top (ENNReal.add_lt_top.mpr ⟨hC,hC⟩).ne))
  rw [zero_mul] at ht
  have h₄ : Tendsto (fun ij : ℕ × ℕ => eLpNorm (f ij.1 - f ij.2) 4 μ ^ 4) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
    intro ij
    exact (fourth_power_le ((hc.mem ij.1).sub (hc.mem ij.2)).1).trans
      (mul_le_mul_right (pow_le_pow_left₀ zero_le (hs' ij) _) _)
  have hh := (ENNReal.continuous_rpow_const (y := (↑(4:ℕ) : ℝ)⁻¹)).continuousAt.tendsto.comp h₄
  simpa only [Function.comp_def, ENNReal.pow_rpow_inv_natCast (by decide : (4:ℕ) ≠ 0),
    ENNReal.zero_rpow_of_pos (by positivity : 0 < (↑(4:ℕ) : ℝ)⁻¹)] using hh

/-- The same sequence of ordered gradients is Cauchy at both exponents. -/
theorem BoundedH₂.first_cauchy (h : BoundedH₂ c r g) (hr : 0 < r)
    (hc : CauchyIn (measure c r) 2 g) :
    CauchyIn (measure c r) 2 (fun n => D₁ (g n)) ∧
      CauchyIn (measure c r) 4 (fun n => D₁ (g n)) := by
  obtain ⟨C,hC,hs⟩ := h.six hr
  have h₂ := h.first_two hr hc
  exact ⟨h₂,h₂.four hC hs⟩

end Curvature.Harmonic.FixedChart
