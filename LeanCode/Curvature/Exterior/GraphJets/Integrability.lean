import Curvature.Exterior.GraphJets.Radii

/-!
# Integrability of the differentiated graph sources

For `st:fd094-1:graph-jets`, the first differentiated equation
contains a quadratic Hessian term. Its sixth norm is controlled by
the square of the twelfth norm. At higher orders the only unbounded
factor enters linearly.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal
noncomputable section

namespace Curvature.Exterior.GraphJets

open Interior (Space O μ)

def firstCost (D K : ℝ) := 24*D + 4*D*K^2

def higherCost (D K : ℝ) := 8*D + 2*D*K

variable {r D K a b : ℝ} {v : Space → ℝ}
    {E : Type*} [NormedAddCommGroup E] {w : Space → E}

theorem firstCost_nonneg (hD : 0 ≤ D) (hK : 0 ≤ K) : 0 ≤ firstCost D K :=
  add_nonneg (by positivity) (mul_nonneg (by positivity) (pow_nonneg hK 2))

theorem higherCost_nonneg (hD : 0 ≤ D) (hK : 0 ≤ K) : 0 ≤ higherCost D K := by
  unfold higherCost
  positivity

theorem affine_bound {A : ℝ} {g : Space → ℝ} (hr : r ∈ Ioc (0:ℝ) 1)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hc : ContinuousOn v (O r)) (hg : MemLp g 6 (μ r))
    (hv : ∀ z ∈ O r, ‖v z‖ ≤ A + D*g z) :
    MemLp v 6 (μ r) ∧ (eLpNorm v 6 (μ r)).toReal ≤ 8*A + D*(eLpNorm g 6 (μ r)).toReal := by
  have h₀ := bounded (u := fun _ => A) (L := A) hr (Or.inl rfl) continuousOn_const
    (fun _ _ => (Real.norm_of_nonneg hA).le)
  rw [ENNReal.ofReal_ofNat] at h₀
  have h₁ : MemLp (D • g) 6 (μ r) := hg.const_mul D
  have hle : eLpNorm v 6 (μ r) ≤ eLpNorm (fun _ => A) 6 (μ r) + eLpNorm (D • g) 6 (μ r) :=
    (eLpNorm_mono_ae_real ((ae_restrict_mem (show MeasurableSet (O r) from
      measurableSet_ball)).mono hv)).trans (eLpNorm_add_le h₀.1.1 h₁.1 (by norm_num))
  have hf := ENNReal.add_lt_top.mpr ⟨h₀.1.2,h₁.2⟩
  refine ⟨⟨hc.aestronglyMeasurable measurableSet_ball,hle.trans_lt hf⟩,
    (ENNReal.toReal_mono hf.ne hle).trans ?_⟩
  rw [ENNReal.toReal_add h₀.1.2.ne h₁.2.ne,eLpNorm_const_smul,Real.enorm_of_nonneg hD,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hD]
  exact add_le_add h₀.2 le_rfl

private theorem square_norm (w : Space → E) (r : ℝ) :
    eLpNorm (fun z => ‖w z‖^2) 6 (μ r) = eLpNorm w 12 (μ r) ^ 2 := by
  simpa only [Real.rpow_two,ENNReal.rpow_two,ENNReal.ofReal_ofNat,
    show (6:ℝ≥0∞)*2 = 12 by norm_num] using
    eLpNorm_norm_rpow (μ := μ r) (p := 6) w (by norm_num : (0:ℝ) < 2)

/-- Absorb the mixed term by `2 a |w| ≤ a² + |w|²`. This does not
divide by either small parameter. -/
theorem first_integrability (hr : r ∈ Ioc (0:ℝ) 1) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) (hc : ContinuousOn v (O r))
    (hw : MemLp w 12 (μ r)) (hk : (eLpNorm w 12 (μ r)).toReal ≤ K*b)
    (hv : ∀ z ∈ O r, ‖v z‖ ≤ D*a*(1+‖w z‖) + D*(a+‖w z‖)*‖w z‖) :
    MemLp v 6 (μ r) ∧ (eLpNorm v 6 (μ r)).toReal ≤ firstCost D K * b := by
  have hb₀ := ha.trans hab
  have hg : MemLp (fun z => ‖w z‖^2) 6 (μ r) :=
    ⟨hw.1.norm.pow 2,by rw [square_norm]; exact ENNReal.pow_lt_top hw.2⟩
  have hdom (z) (hz : z ∈ O r) : ‖v z‖ ≤ 3*D*b + 2*D*‖w z‖^2 := by
    have h : a*(1+‖w z‖) + (a+‖w z‖)*‖w z‖ ≤ 3*b + 2*‖w z‖^2 := by
      linarith only [sq_nonneg (a - ‖w z‖),mul_le_mul_of_nonneg_left (hab.trans hb) ha,hab]
    exact (hv z hz).trans (by linarith only [mul_le_mul_of_nonneg_left h hD])
  obtain ⟨hm,he⟩ := affine_bound hr (by positivity : 0 ≤ 3*D*b)
    (by positivity : 0 ≤ 2*D) hc hg hdom
  rw [square_norm,ENNReal.toReal_pow] at he
  have hk' := (sq_le_sq₀ ENNReal.toReal_nonneg (mul_nonneg hK hb₀)).mpr hk
  refine ⟨hm,he.trans ?_⟩
  unfold firstCost
  linarith only [mul_le_mul_of_nonneg_left hk' hD,
    mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ D*K^2*b)]

theorem higher_integrability (hr : r ∈ Ioc (0:ℝ) 1) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hb₀ : 0 ≤ b) (hb : b ≤ 2) (hc : ContinuousOn v (O r))
    (hw : MemLp w 6 (μ r)) (hk : (eLpNorm w 6 (μ r)).toReal ≤ K*b)
    (hv : ∀ z ∈ O r, ‖v z‖ ≤ D*b*(1+‖w z‖)) :
    MemLp v 6 (μ r) ∧ (eLpNorm v 6 (μ r)).toReal ≤ higherCost D K * b := by
  have h := mul_nonneg hD hb₀
  obtain ⟨hm,he⟩ := affine_bound hr h h hc hw.norm (fun z hz =>
    (hv z hz).trans_eq (by ring))
  rw [eLpNorm_norm] at he
  refine ⟨hm,he.trans ?_⟩
  unfold higherCost
  linarith only [mul_le_mul_of_nonneg_left hk h,
    mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ D*K*b)]

end Curvature.Exterior.GraphJets
