import Curvature.Recovery.Order.Dominated
import Curvature.Recovery.TimeNorms
import Curvature.Sequence.Holder

/-!
# Leaf norms of families of functions

For the leafwise estimates after `st:fd175-1:spatial-data`. A family of data gives a family of
leaves `Y i` with measures. A function on all these leaves takes values in `[0,∞]`, and `f ≲ g`
compares two functions at every point of every leaf with one finite constant. The norms on the
leaves are functions of the datum, and bounds for them are again uniform. The triangle inequality,
Hölder's inequality and interpolation hold in this form without assumptions of finiteness, which is
the use of `st:xb-175:product-interpolation` and `st:a25-spatial-recovery:background` below.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Curvature.Optical.FixedFace
noncomputable section

namespace Curvature.Recovery.Leafwise

open Optical.FixedFace (Dominated)

variable {ι κ : Type*} {Y : ι → Type*}

/-! ### Measurable families -/

section Regular

variable [∀ i, MeasurableSpace (Y i)] {f g : (Σ i, Y i) → ℝ≥0∞}

/-- A function that is measurable on every leaf. -/
def Regular (f : (Σ i, Y i) → ℝ≥0∞) : Prop := ∀ i, Measurable fun y => f ⟨i,y⟩

namespace Regular

theorem add (hf : Regular f) (hg : Regular g) : Regular fun z => f z + g z :=
  fun i => (hf i).add (hg i)

theorem mul (hf : Regular f) (hg : Regular g) : Regular fun z => f z * g z :=
  fun i => (hf i).mul (hg i)

theorem sum (s : Finset κ) {u : κ → (Σ i, Y i) → ℝ≥0∞} (hu : ∀ k ∈ s, Regular (u k)) :
    Regular fun z => ∑ k ∈ s, u k z :=
  fun i => Finset.measurable_fun_sum s fun k hk => hu k hk i

theorem prod (s : Finset κ) {u : κ → (Σ i, Y i) → ℝ≥0∞} (hu : ∀ k ∈ s, Regular (u k)) :
    Regular fun z => ∏ k ∈ s, u k z :=
  fun i => Finset.measurable_fun_prod s fun k hk => hu k hk i

end Regular

end Regular

/-! ### Exponents -/

/-- The sum of two reciprocals, from the real reciprocals. -/
theorem exponent_two {p q r : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (h : p.toReal⁻¹ + q.toReal⁻¹ = r.toReal⁻¹) : p⁻¹ + q⁻¹ = r⁻¹ := by
  have hp' := ENNReal.inv_ne_top.mpr hp
  have hq' := ENNReal.inv_ne_top.mpr hq
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨hp',hq'⟩)
    (ENNReal.inv_ne_top.mpr hr),ENNReal.toReal_add hp' hq',ENNReal.toReal_inv,ENNReal.toReal_inv,
    ENNReal.toReal_inv,h]

/-- The sum of three reciprocals, from the real reciprocals. -/
theorem exponent_three {p q u r : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) (hu : u ≠ 0) (hr : r ≠ 0)
    (h : p.toReal⁻¹ + q.toReal⁻¹ + u.toReal⁻¹ = r.toReal⁻¹) : p⁻¹ + q⁻¹ + u⁻¹ = r⁻¹ := by
  have hp' := ENNReal.inv_ne_top.mpr hp
  have hq' := ENNReal.inv_ne_top.mpr hq
  have hu' := ENNReal.inv_ne_top.mpr hu
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hp',hq'⟩,
    hu'⟩) (ENNReal.inv_ne_top.mpr hr),ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hp',hq'⟩) hu',
    ENNReal.toReal_add hp' hq',ENNReal.toReal_inv,ENNReal.toReal_inv,ENNReal.toReal_inv,
    ENNReal.toReal_inv,h]

/-! ### Norms -/

section Size

variable [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (Y i)) {f g h : (Σ i, Y i) → ℝ≥0∞}
  {F G W Z : ι → ℝ≥0∞} {p q r u v : ℝ≥0∞}

/-- The norms in `L^p` on the leaves. -/
def size (p : ℝ≥0∞) (f : (Σ i, Y i) → ℝ≥0∞) (i : ι) : ℝ≥0∞ := eLpNorm (fun y => f ⟨i,y⟩) p (μ i)

variable {μ}

theorem size_le (h : ∀ z, f z ≤ g z) (p : ℝ≥0∞) (i : ι) : size μ p f i ≤ size μ p g i :=
  eLpNorm_mono_enorm fun y => by simpa only [enorm_eq_self] using h ⟨i,y⟩

theorem size_mono (hg : Regular g) (h : f ≲ g) (p : ℝ≥0∞) : size μ p f ≲ size μ p g := by
  obtain ⟨K,hK⟩ := h
  refine ⟨K,fun i => (size_le (g := fun z => K * g z) hK p i).trans_eq ?_⟩
  exact extended_norm_scale (hg i).aemeasurable (K : ℝ≥0∞) p

theorem size_sum (hp : 1 ≤ p) (s : Finset κ) {u : κ → (Σ i, Y i) → ℝ≥0∞}
    (hu : ∀ k ∈ s, Regular (u k)) (h : ∀ k ∈ s, size μ p (u k) ≲ F) :
    size μ p (fun z => ∑ k ∈ s, u k z) ≲ F := by
  refine .le_of (fun i => ?_) (Dominated.sum s h)
  have h := eLpNorm_sum_le (μ := μ i) (s := s) (f := fun k y => u k ⟨i,y⟩)
    (fun k hk => (hu k hk i).aestronglyMeasurable) hp
  refine (eLpNorm_mono_enorm fun y => ?_).trans h
  rw [Finset.sum_apply]

theorem size_add (hp : 1 ≤ p) (hf : Regular f) (hg : Regular g) (h₁ : size μ p f ≲ F)
    (h₂ : size μ p g ≲ F) : size μ p (fun z => f z + g z) ≲ F :=
  .le_of (fun i => eLpNorm_add_le (hf i).aestronglyMeasurable (hg i).aestronglyMeasurable hp)
    (h₁.add h₂)

/-- Hölder's inequality for two factors. -/
theorem size_mul (hr : p⁻¹ + q⁻¹ = r⁻¹) (hf : Regular f) (hg : Regular g)
    (h₁ : size μ p f ≲ F) (h₂ : size μ q g ≲ G) :
    size μ r (fun z => f z * g z) ≲ fun i => F i * G i :=
  .le_of (fun i => extended_norm_product (hf i).aemeasurable (hg i).aemeasurable hr) (h₁.mul h₂)

/-- Hölder's inequality for three factors. -/
theorem size_mul_three (hr : p⁻¹ + q⁻¹ + u⁻¹ = r⁻¹) (hf : Regular f) (hg : Regular g)
    (hh : Regular h) (h₁ : size μ p f ≲ F) (h₂ : size μ q g ≲ G) (h₃ : size μ u h ≲ W) :
    size μ r (fun z => f z * g z * h z) ≲ fun i => F i * G i * W i :=
  size_mul (p := (p⁻¹ + q⁻¹)⁻¹) (by rw [inv_inv]; exact hr) (hf.mul hg) hh
    (size_mul (inv_inv _).symm hf hg h₁ h₂) h₃

/-- Hölder's inequality for four factors. -/
theorem size_mul_four {w : (Σ i, Y i) → ℝ≥0∞} (hr : p⁻¹ + q⁻¹ + u⁻¹ + v⁻¹ = r⁻¹)
    (hf : Regular f) (hg : Regular g) (hh : Regular h) (hw : Regular w) (h₁ : size μ p f ≲ F)
    (h₂ : size μ q g ≲ G) (h₃ : size μ u h ≲ W) (h₄ : size μ v w ≲ Z) :
    size μ r (fun z => f z * g z * h z * w z) ≲ fun i => F i * G i * W i * Z i :=
  size_mul (p := (p⁻¹ + q⁻¹ + u⁻¹)⁻¹) (by rw [inv_inv]; exact hr) ((hf.mul hg).mul hh) hw
    (size_mul_three (inv_inv _).symm hf hg hh h₁ h₂ h₃) h₄

/-- Interpolation between two exponents. -/
theorem size_interpolate (hf : Regular f) {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1)
    (he : ENNReal.ofReal (1-θ) / p + ENNReal.ofReal θ / q = r⁻¹) (i : ι) :
    size μ r f i ≤ size μ p f i ^ (1-θ) * size μ q f i ^ θ := by
  have h₀ := sub_pos.mpr hθ.2
  have hn {a : ℝ} (ha : 0 < a) (v : ℝ≥0∞) :
      eLpNorm (fun y => f ⟨i,y⟩ ^ a) (v / ENNReal.ofReal a) (μ i) = size μ v f i ^ a := by
    have h := eLpNorm_enorm_rpow (p := v / ENNReal.ofReal a) (μ := μ i) (fun y => f ⟨i,y⟩) ha
    simp only [enorm_eq_self] at h
    rw [h,ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top]
    rfl
  have hi {a : ℝ} (ha : 0 < a) (v : ℝ≥0∞) : (v / ENNReal.ofReal a)⁻¹ = ENNReal.ofReal a / v :=
    ENNReal.inv_div (.inl ENNReal.ofReal_ne_top) (.inl (ENNReal.ofReal_pos.mpr ha).ne')
  have h := extended_norm_product (μ := μ i) (p := p / ENNReal.ofReal (1-θ))
    (q := q / ENNReal.ofReal θ) (r := r) ((hf i).pow_const (1-θ)).aemeasurable
    ((hf i).pow_const θ).aemeasurable (by rw [hi h₀,hi hθ.1,he])
  rw [hn h₀,hn hθ.1] at h
  refine (eLpNorm_mono_enorm fun y => ?_).trans h
  rw [Pi.mul_apply,← ENNReal.rpow_add_of_nonneg _ _ h₀.le hθ.1.le,sub_add_cancel,ENNReal.rpow_one]

/-- The exponent three between two and six. -/
theorem size_three_le (hf : Regular f) (i : ι) :
    size μ 3 f i ≤ size μ 2 f i ^ (1/2:ℝ) * size μ 6 f i ^ (1/2:ℝ) := by
  have h := size_interpolate (μ := μ) (p := 2) (q := 6) (r := 3) hf (θ := 1/2)
    ⟨by norm_num,by norm_num⟩ ?_ i
  · rwa [show (1:ℝ) - 1/2 = 1/2 by norm_num] at h
  · rw [show (1:ℝ) - 1/2 = 1/2 by norm_num,show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      show (6:ℝ≥0∞) = ENNReal.ofReal 6 by simp,show (3:ℝ≥0∞) = ENNReal.ofReal 3 by simp,
      ← ENNReal.ofReal_div_of_pos (by norm_num),← ENNReal.ofReal_div_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num

/-- Bounds at the exponents two and six give a bound at every exponent between them. -/
theorem size_between (hf : Regular f) {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1)
    (he : ENNReal.ofReal (1-θ) / p + ENNReal.ofReal θ / q = r⁻¹) (h₁ : size μ p f ≲ F)
    (h₂ : size μ q f ≲ F) : size μ r f ≲ F := by
  refine .le_of (size_interpolate hf hθ he) (((h₁.rpow (sub_pos.mpr hθ.2).le).mul
    (h₂.rpow hθ.1.le)).le_right fun i => ?_)
  rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_pos.mpr hθ.2).le hθ.1.le,sub_add_cancel,
    ENNReal.rpow_one]

theorem size_three (hf : Regular f) (h₂ : size μ 2 f ≲ F) (h₆ : size μ 6 f ≲ F) :
    size μ 3 f ≲ F :=
  .le_of (size_three_le hf) (((h₂.rpow (by norm_num)).mul (h₆.rpow (by norm_num))).le_right
    fun i => by rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num)

end Size

end Curvature.Recovery.Leafwise
