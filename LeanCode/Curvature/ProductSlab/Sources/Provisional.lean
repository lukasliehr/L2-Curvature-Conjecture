import Curvature.ProductSlab.Sources.Correction

/-!
# Provisional temporal classes and the acceleration correction

Lemma `st:fd158-1:provisional`. The bounds of `A₀` in the fourth norm and pointwise give all norms
in between. The correction `Z = R a` is estimated with `1/6 + 1/7 = 1/p`, and its frame derivatives
with `1/2 + 1/7 = 1/s`. The acceleration identity transfers the finite classes from `Y = TA₀` to
`(Tq,b)` and back, where the product `a ⊗ b` is estimated with `1/3 + 1/p = 1/s`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Fields (mixed_mono mixed_two_top tensorArray)
open Framed (len len_nonneg)

variable {s : ℝ}

/-- The hypotheses of `st:fd158-1:provisional` for the sizes `m` and `M`. -/
structure Framed.ProvisionalBounds (P : Framed s) (B m M : ℝ) : Prop where
  lapse : ∀ z ∈ slab s, 1/2 ≤ P.n z ∧ P.n z ≤ 1
  six : P.mixed ⊤ 6 P.pairs ≤ ENNReal.ofReal (B*m)
  four : P.mixed ⊤ 4 P.pairs₀ ≤ ENNReal.ofReal (B*m)
  sup : ∀ z ∈ slab s, len P.pairs₀ z ≤ B*m
  accel : P.mixed ⊤ 3 P.a + P.mixed ⊤ 7 P.a ≤ ENNReal.ofReal (B*m)
  seven : P.mixed 2 7 P.pairs ≤ ENNReal.ofReal (M*m)
  d_spatial : P.mixed ⊤ 2 (P.d P.pairs) ≤ ENNReal.ofReal m
  d_temporal : P.mixed ⊤ 2 (P.d P.pairs₀) ≤ ENNReal.ofReal m
  finite : P.mixed 2 pE P.Y + P.mixed 2 sE (P.d P.Y) < ⊤

/-- The size `L = ‖(Tq,b)‖_{2,p} + ‖d(Tq,b)‖_{2,s}`. -/
def Framed.rotationSize (P : Framed s) : ℝ≥0∞ :=
  P.mixed 2 pE P.rotationRate + P.mixed 2 sE (P.d P.rotationRate)

theorem Fields.mixed_sup {ι : Type*} [Fintype ι] {B : Fields s} {U : ι → ChartPoint → ℝ} {c : ℝ}
    (h : ∀ z ∈ slab s, len U z ≤ c) : B.mixed ⊤ ⊤ U ≤ ENNReal.ofReal c :=
  Fields.mixed_top_of_leaf fun t ht => by
    rw [Fields.leafSize,eLpNorm_exponent_top]
    refine eLpNormEssSup_le_of_ae_bound (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact h (t,x) ⟨ht,mem_univ x⟩

namespace Framed.ProvisionalBounds

variable {P : Framed s} {B m M : ℝ} (H : P.ProvisionalBounds B m M)
include H

/-- The exponents of the temporal connection from four to infinity. -/
theorem temporal {z : ℝ≥0∞} (hz : 4 ≤ z) : P.mixed ⊤ z P.pairs₀ ≤ ENNReal.ofReal (B*m) :=
  P.metricFamily.mixed_between (fun i => (P.pairs₀_smooth i).continuousOn) (by norm_num) hz le_top
    H.four (Fields.mixed_sup H.sup)

variable (hs : s ≤ 1) (hB : 1 ≤ B) (hm : 0 ≤ m) (hM : 1 ≤ M)
include hs hB hm hM

/-- The bounds of the correction. -/
theorem correction_bounds : P.mixed 2 pE P.correction ≤ ENNReal.ofReal (6*B^2*m^2) ∧
    P.mixed 2 sE (P.d P.correction) ≤ ENNReal.ofReal (6*B^2*(M*m^2)) := by
  have hF := P.metricFamily
  have hq : √2 ≤ 3/2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hq₀ : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hBm : 0 ≤ B*m := mul_nonneg (zero_le_one.trans hB) hm
  have hMm : 0 ≤ M*m := mul_nonneg (zero_le_one.trans hM) hm
  have up {a b : ℝ} (hab : a ≤ b) : ENNReal.ofReal a ≤ ENNReal.ofReal b :=
    ENNReal.ofReal_le_ofReal hab
  have cA (i) : ContinuousOn (P.pairs i) (slab s) := (P.pairs_smooth i).continuousOn
  have cA₀ (i) : ContinuousOn (P.pairs₀ i) (slab s) := (P.pairs₀_smooth i).continuousOn
  have cdA (i) : ContinuousOn (P.d P.pairs i) (slab s) := (P.d_smooth P.pairs_smooth i).continuousOn
  have cdA₀ (i) : ContinuousOn (P.d P.pairs₀ i) (slab s) :=
    (P.d_smooth P.pairs₀_smooth i).continuousOn
  have cR (i) : ContinuousOn (P.mixing i) (slab s) := (P.mixing_smooth i).continuousOn
  have cdR (i) : ContinuousOn (P.d P.mixing i) (slab s) :=
    (P.d_smooth P.mixing_smooth i).continuousOn
  have ca (i) : ContinuousOn (P.a i) (slab s) := (P.a_smooth i).continuousOn
  have cda (i) : ContinuousOn (P.d P.a i) (slab s) := (P.d_smooth P.a_smooth i).continuousOn
  have pair {x y a b : ℝ} {X Y : ℝ≥0∞} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (h₁ : X ≤ ENNReal.ofReal x) (h₂ : Y ≤ ENNReal.ofReal y) :
      ENNReal.ofReal a * X + ENNReal.ofReal b * Y ≤ ENNReal.ofReal (a*x+b*y) := by
    rw [ENNReal.ofReal_add (mul_nonneg ha hx) (mul_nonneg hb hy),ENNReal.ofReal_mul ha,
      ENNReal.ofReal_mul hb]
    exact add_le_add (mul_le_mul_right h₁ _) (mul_le_mul_right h₂ _)
  have r₆ : P.mixed 2 6 P.mixing ≤ ENNReal.ofReal (3*(B*m)) := by
    refine (mixed_two_top hs 6 _).trans (((hF.mixed_pair cA cA₀ hq₀ hq₀ (by norm_num) le_top
      fun y hy => P.mixing_len hy).trans (pair hBm hBm hq₀ hq₀ H.six (H.temporal
        (by norm_num)))).trans (up ?_))
    nlinarith
  have r₇ : P.mixed 2 7 P.mixing ≤ ENNReal.ofReal (3*(B*(M*m))) := by
    refine ((hF.mixed_pair cA cA₀ hq₀ hq₀ (by norm_num) one_le_two
      fun y hy => P.mixing_len hy).trans (pair hMm hBm hq₀ hq₀ H.seven
        ((mixed_two_top hs 7 _).trans (H.temporal (by norm_num))))).trans (up ?_)
    have h₁ : M*m ≤ B*(M*m) := le_mul_of_one_le_left hMm hB
    have h₂ : B*m ≤ B*(M*m) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hm hM)
      (zero_le_one.trans hB)
    have h₃ : √2*(M*m) ≤ 3/2*(M*m) := mul_le_mul_of_nonneg_right hq hMm
    have h₄ : √2*(B*m) ≤ 3/2*(B*m) := mul_le_mul_of_nonneg_right hq hBm
    linarith
  have r₂ : P.mixed ⊤ 2 (P.d P.mixing) ≤ ENNReal.ofReal (3*m) := by
    refine ((hF.mixed_pair cdA cdA₀ hq₀ hq₀ one_le_two le_top
      fun y hy => P.d_mixing_len hy).trans (pair hm hm hq₀ hq₀ H.d_spatial H.d_temporal)).trans
        (up ?_)
    nlinarith
  have a₇ : P.mixed ⊤ 7 P.a ≤ ENNReal.ofReal (B*m) := le_add_self.trans H.accel
  have a₂ : P.mixed ⊤ 2 (P.d P.a) ≤ ENNReal.ofReal m :=
    (mixed_mono fun y hy => (P.skew_temporal.d_bounds hy P).1).trans H.d_temporal
  constructor
  · refine (hF.mixed_product (.of_continuous cR) (.of_continuous ca)
      (fun y _ => P.correction_len y) holder_six_seven (h₁ := 2) (h₂ := ⊤) (by simp) two_ne_zero
        ENNReal.top_ne_zero).trans ((mul_le_mul' r₆ a₇).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine up ?_
    nlinarith [mul_nonneg hBm hBm]
  · have h₁ : P.mixed 2 sE (tensorArray (P.d P.mixing) P.a) ≤
        ENNReal.ofReal (3*m*(B*m)) := by
      refine (hF.mixed_tensor cdR ca holder_two_seven (h₁ := ⊤) (h₂ := 2) (by simp)
        ENNReal.top_ne_zero two_ne_zero).trans ?_
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' r₂ ((mixed_two_top hs 7 _).trans a₇)
    have h₂ : P.mixed 2 sE (tensorArray P.mixing (P.d P.a)) ≤
        ENNReal.ofReal (3*(B*(M*m))*m) := by
      refine (hF.mixed_tensor cR cda ((add_comm _ _).trans holder_two_seven) (h₁ := 2) (h₂ := ⊤)
        (by simp) two_ne_zero ENNReal.top_ne_zero).trans ?_
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' r₇ a₂
    refine (hF.mixed_pair (Fields.tensorArray_continuousOn cdR ca)
      (Fields.tensorArray_continuousOn cR cda) zero_le_one zero_le_one one_le_sE one_le_two
      fun y hy => ?_).trans ((pair (by positivity) (by positivity) zero_le_one zero_le_one h₁
        h₂).trans (up ?_))
    · rw [one_mul,one_mul,Fields.len_tensorArray,Fields.len_tensorArray]
      exact P.d_correction_len hy
    · have hm₂ : 0 ≤ m^2 := sq_nonneg m
      have h₃ : B*m^2 ≤ B*(M*m^2) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hm₂ hM)
        (zero_le_one.trans hB)
      have h₄ : B*(M*m^2) ≤ B^2*(M*m^2) := mul_le_mul_of_nonneg_right
        (by nlinarith) (mul_nonneg (zero_le_one.trans hM) hm₂)
      nlinarith

/-- The class of `(Tq,b)` is finite. -/
theorem rotationSize_lt : P.rotationSize < ⊤ := by
  have hF := P.metricFamily
  obtain ⟨z₁,z₂⟩ := H.correction_bounds hs hB hm hM
  have y₁ : P.mixed 2 pE P.Y < ⊤ := le_self_add.trans_lt H.finite
  have y₂ : P.mixed 2 sE (P.d P.Y) < ⊤ := le_add_self.trans_lt H.finite
  have ca (i) : ContinuousOn (P.a i) (slab s) := (P.a_smooth i).continuousOn
  have cb (i) : ContinuousOn (P.b i) (slab s) := (P.b_smooth i).continuousOn
  have cY (i) : ContinuousOn (P.Y i) (slab s) := (P.Y_smooth i).continuousOn
  have cdY (i) : ContinuousOn (P.d P.Y i) (slab s) := (P.d_smooth P.Y_smooth i).continuousOn
  have cZ (i) : ContinuousOn (P.correction i) (slab s) := (P.correction_smooth i).continuousOn
  have cdZ (i) : ContinuousOn (P.d P.correction i) (slab s) :=
    (P.d_smooth P.correction_smooth i).continuousOn
  have hb : P.mixed 2 pE P.b < ⊤ := by
    refine (hF.mixed_pair cY cZ zero_le_one zero_le_one one_le_pE one_le_two
      fun y hy => ?_).trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top y₁,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (z₁.trans_lt ENNReal.ofReal_lt_top)⟩)
    rw [one_mul,one_mul]
    exact (P.acceleration_len hy (H.lapse y hy)).1.1.trans
      (add_le_add (P.skew_rate.bounds hy).1 le_rfl)
  have a₃ : P.mixed ⊤ 3 P.a < ⊤ := (le_self_add.trans H.accel).trans_lt ENNReal.ofReal_lt_top
  have ht : P.mixed 2 sE (tensorArray P.a P.b) < ⊤ :=
    (hF.mixed_tensor ca cb holder_three_p (h₁ := ⊤) (h₂ := 2) (by simp) ENNReal.top_ne_zero
      two_ne_zero).trans_lt (ENNReal.mul_lt_top a₃ hb)
  refine ENNReal.add_lt_top.mpr ⟨?_,?_⟩
  · refine (hF.mixed_pair cY cb (Real.sqrt_nonneg 2) zero_le_one one_le_pE one_le_two
      fun y hy => ?_).trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        y₁,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb⟩)
    rw [one_mul]
    exact (Fields.len_elim y).trans (add_le_add (P.skew_rate.bounds hy).2.1 le_rfl)
  · refine (hF.mixed_three (Fields.tensorArray_continuousOn ca cb) cdY cdZ zero_le_one
      (a := 1) (b := √2 + 1) (c := 1) (by positivity) zero_le_one one_le_sE one_le_two
      fun y hy => ?_).trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht,ENNReal.mul_lt_top ENNReal.ofReal_lt_top y₂⟩,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (z₂.trans_lt ENNReal.ofReal_lt_top)⟩)
    have h₁ := (len_d_elim P.toFields (P.dt P.q) P.b y).1
    have h₂ := (P.acceleration_len hy (H.lapse y hy)).2.1
    obtain ⟨h₃,h₄,-⟩ := P.skew_rate.d_bounds hy P
    change len (P.d (Sum.elim (P.dt P.q) P.b)) y ≤ _
    linarith

end Framed.ProvisionalBounds

/-- The converse estimate: the class of `Y` is controlled by the class of `(Tq,b)` and the
correction. -/
theorem Framed.Y_size (P : Framed s) (hn : ∀ z ∈ slab s, 1/2 ≤ P.n z ∧ P.n z ≤ 1) :
    P.mixed 2 pE P.Y + P.mixed 2 sE (P.d P.Y) ≤ 3 * ((1 + P.mixed ⊤ 3 P.a) * P.rotationSize +
      P.mixed 2 pE P.correction + P.mixed 2 sE (P.d P.correction)) := by
  have hF := P.metricFamily
  have ca (i) : ContinuousOn (P.a i) (slab s) := (P.a_smooth i).continuousOn
  have cb (i) : ContinuousOn (P.b i) (slab s) := (P.b_smooth i).continuousOn
  have cr (i) : ContinuousOn (P.rotationRate i) (slab s) := (P.rotationRate_smooth i).continuousOn
  have cdr (i) : ContinuousOn (P.d P.rotationRate i) (slab s) :=
    (P.d_smooth P.rotationRate_smooth i).continuousOn
  have cZ (i) : ContinuousOn (P.correction i) (slab s) := (P.correction_smooth i).continuousOn
  have cdZ (i) : ContinuousOn (P.d P.correction i) (slab s) :=
    (P.d_smooth P.correction_smooth i).continuousOn
  have h₁ := hF.mixed_pair (W := P.Y) cr cZ zero_le_three zero_le_one one_le_pE one_le_two
    fun y hy => (P.Y_len hy (hn y hy)).1
  have h₂ := hF.mixed_three (W := P.d P.Y) cdr (Fields.tensorArray_continuousOn ca cb) cdZ
    zero_le_three zero_le_two zero_le_one one_le_sE one_le_two
    fun y hy => (P.Y_len hy (hn y hy)).2
  have h₃ : P.mixed 2 sE (tensorArray P.a P.b) ≤ P.mixed ⊤ 3 P.a * P.mixed 2 pE P.rotationRate :=
    (hF.mixed_tensor ca cb holder_three_p (h₁ := ⊤) (h₂ := 2) (by simp) ENNReal.top_ne_zero
      two_ne_zero).trans (mul_le_mul_right (mixed_mono fun y _ =>
        (len_elim_le (P.dt P.q) P.b y).2) _)
  rw [ENNReal.ofReal_ofNat,ENNReal.ofReal_one,one_mul] at h₁ h₂
  rw [ENNReal.ofReal_ofNat] at h₂
  refine (add_le_add h₁ (h₂.trans (add_le_add (add_le_add le_rfl (mul_le_mul_right h₃ 2))
    le_rfl))).trans ?_
  rw [rotationSize]
  generalize P.mixed ⊤ 3 P.a = α
  generalize P.mixed 2 pE P.rotationRate = x
  generalize P.mixed 2 sE (P.d P.rotationRate) = y
  generalize P.mixed 2 pE P.correction = u
  generalize P.mixed 2 sE (P.d P.correction) = v
  rw [show 3 * ((1 + α) * (x + y) + u + v) = (3 * x + u + (3 * y + 2 * (α * x) + v)) +
    (α * x + 3 * (α * y) + 2 * u + 2 * v) by ring]
  exact le_self_add

/-- **Lemma** `st:fd158-1:provisional`. The constant depends only on `B`. The array `P.correction`
is `Z`, `P.rotationRate` is `(Tq,b)` and `P.rotationSize` is `L`. -/
theorem provisional_classes {B : ℝ} (hB : 1 ≤ B) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {s m M : ℝ} (P : LocalProduct s), 0 ≤ m → m ≤ 1 → 1 ≤ M → P.ProvisionalBounds B m M →
      P.rotationSize < ⊤ ∧ P.mixed 2 7 P.pairs₀ ≤ ENNReal.ofReal (B*m) ∧
      P.mixed 2 pE P.correction ≤ ENNReal.ofReal (C*m^2) ∧
      P.mixed 2 sE (P.d P.correction) ≤ ENNReal.ofReal (C*(M*m^2)) ∧
      P.mixed 2 pE P.Y + P.mixed 2 sE (P.d P.Y) ≤ 3 * ((1 + P.mixed ⊤ 3 P.a) * P.rotationSize +
        P.mixed 2 pE P.correction + P.mixed 2 sE (P.d P.correction)) := by
  refine ⟨6*B^2,by nlinarith,fun {s m M} P hm _ hM H => ?_⟩
  have h := H.correction_bounds P.time hB hm hM
  exact ⟨H.rotationSize_lt P.time hB hm hM,
    (mixed_two_top P.time 7 _).trans (H.temporal (by norm_num)),h.1,h.2,P.toFramed.Y_size H.lapse⟩

end Curvature.Optical.Lapse
