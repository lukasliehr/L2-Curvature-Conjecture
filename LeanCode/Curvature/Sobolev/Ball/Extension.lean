import Curvature.Sobolev.Ball.Fourier

/-!
# Convert the sum estimates to the ordered square norms

Step 2 of `st:fourier:ball-sobolev`. The same reflected function is used
for the value, gradient and Hessian. The target dimension does not enter
the factors √2 and √6.
-/

open Filter MeasureTheory Metric Set Finset TopologicalSpace
open scoped ENNReal
noncomputable section

namespace Curvature.Sobolev.Ball

open Curvature.Extension.Ball.Density

abbrev region := BallApprox.domain (V := X)
abbrev χ := Cutoff.standard 3

def M₀ := Cutoff.M₀ 3 2
def A (R : ℝ) := Real.sqrt 6 * χ.M₂ R 2
def B (R : ℝ) := Real.sqrt 2 * χ.M₁ R 2

variable {E : Type*} [NormedAddCommGroup E]
    {Ω : Region} {f : X → E} {G : X → Gradient 3 E} {T : X → Hessian 3 E}
    {m : ℕ} {R : ℝ} {c : X}

theorem size_top (f : X → E) : size ⊤ f = (eLpNorm f 2 volume).toReal := by
  rw [size, Opens.coe_top, Measure.restrict_univ]

theorem Q_nonneg (m : ℕ) (Ω : Region) (f : X → E) (G : X → Gradient 3 E) (T : X → Hessian 3 E) :
    0 ≤ Q Ω m f G T := Real.sqrt_nonneg _

theorem size_le_Q : size Ω f ≤ Q Ω m f G T :=
  Real.le_sqrt_of_sq_le (by split_ifs <;> nlinarith [sq_nonneg (size Ω G), sq_nonneg (size Ω T)])

theorem gradient_le_Q (hm : 1 ≤ m) : size Ω G ≤ Q Ω m f G T := by
  unfold Q
  rw [if_pos hm]
  exact Real.le_sqrt_of_sq_le (by split <;> nlinarith [sq_nonneg (size Ω f), sq_nonneg (size Ω T)])

section Norms

variable [NormedSpace ℝ E]

theorem size_sum (h : OrderedData Ω m 2 f G T) :
    (orderedSize Ω m 2 f G T).toReal = size Ω f + (if 1 ≤ m then size Ω G else 0) +
      if 2 ≤ m then size Ω T else 0 := by
  simp only [orderedSize, size]
  split_ifs <;> simp only [add_zero, ENNReal.toReal_add h.value.2.ne h.first.2.ne,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h.value.2.ne,h.first.2.ne⟩) h.second.2.ne,
    ENNReal.toReal_add h.value.2.ne h.second.2.ne]

theorem Q_le_sum (h : OrderedData Ω m 2 f G T) :
    Q Ω m f G T ≤ (orderedSize Ω m 2 f G T).toReal := by
  have ha := size_nonneg Ω f
  have hb := size_nonneg Ω G
  have hc := size_nonneg Ω T
  rw [Q, size_sum h]
  split_ifs <;> exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩

theorem sum_le_Q_one (h : OrderedData Ω 1 2 f G T) :
    (orderedSize Ω 1 2 f G T).toReal ≤ Real.sqrt 2 * Q Ω 1 f G T := by
  rw [size_sum h, Q]
  norm_num
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (size Ω f - size Ω G)]

theorem sum_le_Q_two (h : OrderedData Ω 2 2 f G T) :
    (orderedSize Ω 2 2 f G T).toReal ≤ Real.sqrt 3 * Q Ω 2 f G T := by
  rw [size_sum h, Q]
  norm_num
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (size Ω f - size Ω G), sq_nonneg (size Ω f - size Ω T),
    sq_nonneg (size Ω T - size Ω G)]

end Norms

theorem extend_Q [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hr : 0 < R)
    (h : OrderedData (region c R) m 2 f G T) (hm : m ≤ 2) :
    ∃ G' T', OrderedData ⊤ m 2 (χ.extend c R f) G' T' ∧
      Q ⊤ m (χ.extend c R f) G' T' ≤ χ.bound m R 2 * (orderedSize (region c R) m 2 f G T).toReal := by
  obtain ⟨G',T',hh,he⟩ := χ.ordered_extension hr (by norm_num) (by simp) hm h
  have hh' := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := χ.bound m R 2)) h.finite
  refine ⟨G',T',hh,(Q_le_sum hh).trans ?_⟩
  have ht := ENNReal.toReal_mono hh'.ne he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (χ.bound_pos hr m 2).le] at ht
  exact ht

end Curvature.Sobolev.Ball
