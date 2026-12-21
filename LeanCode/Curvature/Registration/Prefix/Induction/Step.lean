import Curvature.Registration.Prefix.Induction.Constants

/-!
# One simultaneous order step

First control the sum over a fixed family. All terms below the
new order use the preceding constants on this very family.
The family used later to compare two endpoints may vary with them.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Registration.Prefix.Induction.Factors

open Sequence (ellTwo)
variable (f : Factors) {j : ℕ} (s : Stage)
    {η δ Tlow ℓ : ℝ} (hη : η ∈ Ioc (0:ℝ) 1) (hs : s.τ ≤ 1) (hw : ℓ ≤ f.τ j s η)

include hη hw in
theorem coefficient :
    2 * (ENNReal.ofReal (√ℓ) * ENNReal.ofReal f.A) ≤ 1 := by
  have hh := (width_bounds f.A_ge (f.L_ge j s) hη.1 hw).2.1
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact ENNReal.ofReal_le_one.mpr (by linarith)

include hη hs hw in
theorem local_bound {ι : Type*} [Countable ι] {Q : ℕ → ℝ≥0∞}
    {D Y G : ℕ → ι → ℝ≥0∞} {I V total X : ι → ℝ≥0∞}
    {a b a₀ : ℝ≥0∞}
    (hprev : Lower j Q D Y G f.K (ENNReal.ofReal s.C) f.flux (f.B * ENNReal.ofReal s.C))
    (hV : ellTwo V ≤ ENNReal.ofReal s.C * Q j)
    (ht : ∀ i, total i ≤ V i + Y j i)
    (hi : ellTwo I ≤ f.T*a)
    (hd : ∀ i, D j i ≤ f.B*(b + ENNReal.ofReal η))
    (hg : ellTwo (G 0) ≤ f.P*a₀)
    (hy : ∀ i, Y j i < ⊤)
    (he : ∀ i, Y j i ≤ f.energy * (I i + ENNReal.ofReal (√ℓ) * X i +
      ENNReal.ofReal (√ℓ) * Y j i))
    (hx : ∀ i, X i ≤ f.source * (D j i * G 0 i + rest j D Y G i + Y j i)) :
    ellTwo total ≤ ENNReal.ofReal (f.L j s) *
      (Q j + a + ENNReal.ofReal (√ℓ) * a₀ * (b + ENNReal.ofReal η)) := by
  have hρ : ENNReal.ofReal (√ℓ) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (Real.sqrt_le_one.mpr
      (hw.trans ((f.τ_le j s η).trans hs)))
  have hh (i : ι) := member_estimate (hy i) (he i) (hx i) f.A_bound (f.coefficient s hη hw)
  exact (Induction.family_le hV hi hd hg hprev.rest_le hρ ht hh).trans
    (mul_le_mul_left (f.family_bound j s) _)

include hη hs hw in
theorem advance_endpoint {Q a b a₀ : ℝ} {Y : ℝ≥0∞}
    (hQ : 0 ≤ Q) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha₀ : 0 ≤ a₀)
    (hle : a₀ ≤ a) (hz : a₀ ≤ η)
    (hy : Y ≤ ENNReal.ofReal (f.L j s) *
      (ENNReal.ofReal Q + ENNReal.ofReal a +
        ENNReal.ofReal (√ℓ) * ENNReal.ofReal a₀ * (ENNReal.ofReal b + ENNReal.ofReal η)))
    (ht : ENNReal.ofReal b ≤ ENNReal.ofReal f.terminal * Y) :
    b ≤ f.U j s * (Q + a) := by
  have hl := zero_le_one.trans (f.L_ge j s)
  have he := ht.trans (mul_le_mul' (f.terminal_bound j s) hy)
  have hη' := hη.1
  have hh : b ≤ f.L j s * (f.L j s * (Q+a + √ℓ*a₀*(b+η))) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ f.L j s *
      (f.L j s * (Q+a + √ℓ*a₀*(b+η))))]
    simpa only [ENNReal.ofReal_mul hl,ENNReal.ofReal_add (add_nonneg hQ ha)
      (by positivity : 0 ≤ √ℓ*a₀*(b+η)),ENNReal.ofReal_add hQ ha,
      ENNReal.ofReal_mul (by positivity : 0 ≤ √ℓ*a₀),ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ENNReal.ofReal_add hb hη'.le] using he
  obtain ⟨hlp,_,hc⟩ := width_bounds f.A_ge (f.L_ge j s) hη.1 hw
  exact endpoint hQ hb ha₀ hle hz hη.2 (hlp.trans hs) (f.L_ge j s) hc le_rfl hh

include hη hs hw in
theorem advance_family {Q a b a₀ : ℝ} {Y : ℝ≥0∞}
    (δ Tlow : ℝ)
    (hQ : 0 ≤ Q) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha₀ : 0 ≤ a₀)
    (hle : a₀ ≤ a) (hz : a₀ ≤ η)
    (ha' : a ≤ f.globalFactor j s η δ Tlow * Q)
    (hb' : b ≤ f.globalFactor j s η δ Tlow * Q)
    (hy : Y ≤ ENNReal.ofReal (f.L j s) *
      (ENNReal.ofReal Q + ENNReal.ofReal a +
        ENNReal.ofReal (√ℓ) * ENNReal.ofReal a₀ * (ENNReal.ofReal b + ENNReal.ofReal η))) :
    Y ≤ ENNReal.ofReal (f.advance j s η δ Tlow hη.1).C * ENNReal.ofReal Q := by
  have hl := zero_le_one.trans (f.L_ge j s)
  have hη' := hη.1
  have hr := Real.sqrt_le_one.mpr (hw.trans ((f.τ_le j s η).trans hs))
  have hu : √ℓ * a₀ ≤ a₀ := mul_le_of_le_one_left ha₀ hr
  have h₁ := mul_le_of_le_one_left hb (hu.trans (hz.trans hη.2))
  have h₂ := (mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) ha₀)
    hη.2).trans (hu.trans hle)
  have he : Q + a + √ℓ * a₀ * (b + η) ≤ (1 + 3 * f.globalFactor j s η δ Tlow) * Q := by
    linarith only [h₁,h₂,ha',hb']
  have ht := (mul_le_mul_of_nonneg_left he hl).trans
    ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
      (f.family_le j s η δ Tlow hη.1) hQ))
  have hC := zero_le_one.trans (f.advance j s η δ Tlow hη.1).one_le
  refine hy.trans ?_
  simpa only [ENNReal.ofReal_mul hl,ENNReal.ofReal_add (add_nonneg hQ ha)
    (by positivity : 0 ≤ √ℓ*a₀*(b+η)),ENNReal.ofReal_add hQ ha,
    ENNReal.ofReal_mul (by positivity : 0 ≤ √ℓ*a₀),ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ENNReal.ofReal_add hb hη'.le,ENNReal.ofReal_mul hC] using ENNReal.ofReal_le_ofReal ht

end Curvature.Registration.Prefix.Induction.Factors
