import Curvature.Elliptic.ScalarChart.Inverse.Cutoff

/-!
# Second derivatives of an energy solution in a small chart

Lemma `st:preliminaries:reference-initial:inverse`. The estimate for compact tests is applied
to the solution multiplied by dilated cutoffs. The commutator tends to zero in `L^p`, and the
derivatives of the cut solutions agree eventually with those of the solution at every point.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Elliptic.ScalarChart.Inverse

open Sobolev (classicalGradient axis S₃)

section Core

variable {g : Field Mat} (hg : Metric g) {p p₁ r t : ℝ≥0∞} [ENNReal.HolderTriple 3 p₁ p]
  [ENNReal.HolderTriple r 2 p] [ENNReal.HolderTriple t 6 p] (hp : 1 ≤ p) (hr : 3 * r.toReal⁻¹ < 1)
  (ht : 3 * t.toReal⁻¹ < 2) {K : ℝ} (hK : 0 < K)
  (hs : eLpNorm (fun x => (g x)⁻¹ - 1) ⊤ volume + eLpNorm (b g) 3 volume ≤ ENNReal.ofReal (2*K)⁻¹)
  (hE : ∀ v : Field ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
    eLpNorm (hess v) p volume ≤ ENNReal.ofReal K * eLpNorm (lap v) p volume ∧
    eLpNorm (classicalGradient v) p₁ volume ≤ ENNReal.ofReal K * eLpNorm (lap v) p volume)
  {u : Field ℝ} (hu : ContDiff ℝ ∞ u) (h₆ : MemLp u 6 volume) (h₂ : MemLp (classicalGradient u) 2 volume)

/-- The commutator with the cutoff of radius `n+1`. -/
def error (g : Field Mat) (u : Field ℝ) (n : ℕ) (x : Point) : ℝ :=
  classical g (fun y => χ n y * u y) x - χ n x * classical g u x

include hg hr ht hp hs hu h₆ h₂

omit hr ht in
theorem error_bound : ∃ (M : ℝ) (G : Field ℝ), 0 ≤ M ∧ MemLp G 2 volume ∧ ∀ n,
    eLpNorm (error g u n) p volume ≤ eLpNorm (classicalGradient (χ n)) r volume * eLpNorm G 2 volume +
      ENNReal.ofReal M * (eLpNorm (hess (χ n)) t volume * eLpNorm u 6 volume) := by
  have hi : Continuous fun x => (g x)⁻¹ := hg.inverse_smooth.continuous
  let M := ‖(1 : Mat)‖ + (2*K)⁻¹ ⊔ 0
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) (le_max_right _ _)
  have hb : ∀ᵐ x ∂(volume : Measure Point), ‖(g x)⁻¹‖ ≤ M := by
    have he : eLpNormEssSup (fun x => (g x)⁻¹ - 1) (volume : Measure Point) ≤ ENNReal.ofReal (2*K)⁻¹ := by
      rw [← eLpNorm_exponent_top]
      exact le_self_add.trans hs
    filter_upwards [ae_le_eLpNormEssSup (f := fun x => (g x)⁻¹ - 1) (μ := (volume : Measure Point))]
      with x hx
    have h := hx.trans he
    rw [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff'] at h
    have h' : ‖(g x)⁻¹ - 1‖ ≤ (2*K)⁻¹ ⊔ 0 := h.elim (·.trans (le_max_left _ _)) (·.trans (le_max_right _ _))
    calc ‖(g x)⁻¹‖ = ‖1 + ((g x)⁻¹ - 1)‖ := by rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right h' _)
  let G : Field ℝ := fun x => 2 * M * ‖classicalGradient u x‖ + ‖u x‖ * ‖b g x‖
  have h₃ : MemLp (b g) 3 volume := ⟨hg.b_smooth.continuous.aestronglyMeasurable,
    (le_add_self.trans hs).trans_lt ENNReal.ofReal_lt_top⟩
  haveI : ENNReal.HolderTriple 6 3 2 := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),ENNReal.toReal_add (by simp) (by simp)]
    norm_num⟩
  have hG : MemLp G 2 volume := (h₂.norm.const_mul (2*M)).add (MemLp.mul' h₃.norm h₆.norm)
  refine ⟨M,G,hM,hG,fun n => ?_⟩
  have hD : Continuous (classicalGradient (χ n)) := (gradient_smooth (χ_smooth n)).continuous
  have hH : Continuous (hess (χ n)) := (hess_smooth (χ_smooth n)).continuous
  have hs₁ : AEStronglyMeasurable (fun x => ‖classicalGradient (χ n) x‖ • G x) volume :=
    hD.norm.aestronglyMeasurable.smul hG.1
  have hs₂ : AEStronglyMeasurable (fun x => ‖hess (χ n) x‖ • ‖u x‖) volume :=
    (hH.norm.smul hu.continuous.norm).aestronglyMeasurable
  have h₀ : ∀ᵐ x ∂(volume : Measure Point), ‖error g u n x‖ ≤
      ‖‖classicalGradient (χ n) x‖ • G x + M • (‖hess (χ n) x‖ • ‖u x‖)‖ := by
    filter_upwards [hb] with x hx
    refine (commutator (χ_smooth n) hu g x).trans (le_trans ?_ (le_abs_self _))
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hx (by positivity))
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx zero_le_two)
      (norm_nonneg (classicalGradient u x))
    exact add_le_add_left this _
  refine (eLpNorm_mono_ae h₀).trans ((eLpNorm_add_le hs₁ (hs₂.const_smul M) hp).trans ?_)
  refine add_le_add ?_ ?_
  · have h := eLpNorm_smul_le_mul_eLpNorm (p := r) (q := 2) (r := p) (μ := volume) hG.1
      hD.norm.aestronglyMeasurable
    rwa [eLpNorm_norm] at h
  · refine (eLpNorm_const_smul_le (c := M)).trans ?_
    rw [← ofReal_norm,Real.norm_of_nonneg hM]
    refine mul_le_mul_right ?_ _
    have h := eLpNorm_smul_le_mul_eLpNorm (p := t) (q := 6) (r := p) (μ := volume)
      hu.continuous.norm.aestronglyMeasurable hH.norm.aestronglyMeasurable
    rwa [eLpNorm_norm,eLpNorm_norm] at h

theorem error_tendsto : Tendsto (fun n => eLpNorm (error g u n) p volume) atTop (𝓝 0) := by
  obtain ⟨M,G,hM,hG,hb⟩ := error_bound (r := r) (t := t) hg hp hs hu h₆ h₂
  have h₁ := ENNReal.Tendsto.mul_const (b := eLpNorm G 2 volume) (gradient_decay hr) (.inr hG.2.ne)
  have h₃ := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M)
    (ENNReal.Tendsto.mul_const (b := eLpNorm u 6 volume) (hess_decay ht) (.inr h₆.2.ne))
    (.inr ENNReal.ofReal_ne_top)
  have h := h₁.add h₃
  rw [zero_mul,zero_mul,mul_zero,add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) hb

include hK hE

theorem limit {f : Field ℝ} (hf : MemLp f p volume) (hw : Weak g u f) :
    eLpNorm (hess u) p volume ≤ ENNReal.ofReal (2*K) * eLpNorm f p volume ∧
    eLpNorm (classicalGradient u) p₁ volume ≤ ENNReal.ofReal (2*K) * eLpNorm f p volume := by
  have he : classical g u =ᵐ[volume] f :=
    (hg.weak_iff (smooth_gradient hu) (smooth_hessian hu) hw.1).mp hw
  let v (n : ℕ) : Field ℝ := fun y => χ n y * u y
  have hv (n : ℕ) : ContDiff ℝ ∞ (v n) := (χ_smooth n).mul hu
  have hk (n : ℕ) : HasCompactSupport (v n) := (χ_support n).mul_right
  let c (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (2*K) * (eLpNorm f p volume + eLpNorm (error g u n) p volume)
  have hc : Tendsto c atTop (𝓝 (ENNReal.ofReal (2*K) * eLpNorm f p volume)) := by
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2*K))
      ((tendsto_const_nhds (x := eLpNorm f p volume)).add
        (error_tendsto (r := r) (t := t) hg hp hr ht hs hu h₆ h₂)) (.inr ENNReal.ofReal_ne_top)
    rwa [add_zero] at h
  have hA (n : ℕ) : eLpNorm (classical g (v n)) p volume ≤
      eLpNorm f p volume + eLpNorm (error g u n) p volume := by
    have hd : classical g (v n) =ᵐ[volume] (fun x => χ n x * f x) + error g u n := by
      filter_upwards [he] with x hx
      change _ = χ n x * f x + (classical g (v n) x - χ n x * classical g u x)
      rw [hx]
      ring
    have hm₁ : AEStronglyMeasurable (fun x => χ n x * f x) volume :=
      (χ_smooth n).continuous.aestronglyMeasurable.mul hf.1
    have hm₂ : AEStronglyMeasurable (error g u n) volume := by
      have hl (w : Field ℝ) (hw : ContDiff ℝ ∞ w) : AEStronglyMeasurable (classical g w) volume :=
        (hg.expression_local (smooth_gradient hw) (smooth_hessian hw)).aestronglyMeasurable
      exact (hl _ (hv n)).sub ((χ_smooth n).continuous.aestronglyMeasurable.mul (hl _ hu))
    rw [eLpNorm_congr_ae hd]
    refine (eLpNorm_add_le hm₁ hm₂ hp).trans (add_le_add_left (eLpNorm_mono fun x => ?_) _)
    rw [norm_mul]
    have h : χ n x ∈ Icc (0:ℝ) 1 := CZ.Cut.bounds (radius_pos n) x
    exact mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_of_nonneg h.1]; exact h.2)
  have hb (n : ℕ) : eLpNorm (hess (v n)) p volume ≤ c n ∧
      eLpNorm (classicalGradient (v n)) p₁ volume ≤ c n := by
    have h := compact_estimate hg hp hK hs (hv n) (hk n) (hE _ (hv n) (hk n)).1 (hE _ (hv n) (hk n)).2
    exact ⟨h.1.trans (mul_le_mul_right (hA n) _),h.2.trans (mul_le_mul_right (hA n) _)⟩
  have hg₁ (x : Point) : ∀ᶠ n in atTop, classicalGradient (v n) =ᶠ[𝓝 x] classicalGradient u := by
    filter_upwards [eventually_germ u x] with n hn
    filter_upwards [hn.fderiv (𝕜 := ℝ)] with y hy
    rw [classicalGradient,classicalGradient,hy]
  have hg₂ (x : Point) : ∀ᶠ n in atTop, hess (v n) x = hess u x := by
    filter_upwards [hg₁ x] with n hn
    rw [hess,classicalGradient,hn.fderiv_eq]
    rfl
  constructor
  · refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun n => (hess_smooth (hv n)).continuous.aestronglyMeasurable) (hess u)
      (.of_forall fun x => tendsto_const_nhds.congr' ((hg₂ x).mono fun n hn => hn.symm))).trans ?_
    exact (liminf_le_liminf (.of_forall fun n => (hb n).1)).trans hc.liminf_eq.le
  · refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun n => (gradient_smooth (hv n)).continuous.aestronglyMeasurable) (classicalGradient u)
      (.of_forall fun x => tendsto_const_nhds.congr'
        ((hg₁ x).mono fun n hn => hn.self_of_nhds.symm))).trans ?_
    exact (liminf_le_liminf (.of_forall fun n => (hb n).2)).trans hc.liminf_eq.le

end Core

section Exponents

theorem triple_iff {a c d : ℝ≥0∞} (ha : a⁻¹ ≠ ⊤) (hc : c⁻¹ ≠ ⊤) (hd : d⁻¹ ≠ ⊤) :
    ENNReal.HolderTriple a c d ↔ a.toReal⁻¹ + c.toReal⁻¹ = d.toReal⁻¹ := by
  rw [ENNReal.holderTriple_iff,← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨ha,hc⟩) hd,
    ENNReal.toReal_add ha hc,ENNReal.toReal_inv,ENNReal.toReal_inv,ENNReal.toReal_inv]

theorem three_halves : ENNReal.ofReal (3/2) = 3/2 := by
  rw [ENNReal.ofReal_div_of_pos two_pos,ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]

/-- The constant of the compact estimates at both exponents. -/
def K : ℝ := max 1 (max (2 * CZ.C (3/2)) (max (CZ.C 2) (S₃ * CZ.C 2)))

theorem K_pos : 0 < K := zero_lt_one.trans_le (le_max_left _ _)

variable {v : Field ℝ} (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v)
include hv hk

theorem compact_half : eLpNorm (hess v) (3/2) volume ≤
      ENNReal.ofReal K * eLpNorm (lap v) (3/2) volume ∧
    eLpNorm (classicalGradient v) 3 volume ≤ ENNReal.ofReal K * eLpNorm (lap v) (3/2) volume := by
  have hC := CZ.one_le_C (3/2)
  have h₀ : 2 * CZ.C (3/2) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have h := second_derivatives hv hk (by norm_num : (1:ℝ) < 3/2)
  rw [three_halves] at h
  refine ⟨h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _),
    (gradient_three hv hk).trans ((mul_le_mul_right h 2).trans ?_)⟩
  have he : 2 * ENNReal.ofReal (CZ.C (3/2)) = ENNReal.ofReal (2 * CZ.C (3/2)) := by
    rw [ENNReal.ofReal_mul two_pos.le,ENNReal.ofReal_ofNat]
  rw [← mul_assoc,he]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h₀) _

theorem compact_two : eLpNorm (hess v) 2 volume ≤ ENNReal.ofReal K * eLpNorm (lap v) 2 volume ∧
    eLpNorm (classicalGradient v) 6 volume ≤ ENNReal.ofReal K * eLpNorm (lap v) 2 volume := by
  have h := second_derivatives hv hk one_lt_two
  rw [ENNReal.ofReal_ofNat] at h
  refine ⟨h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))) _),
    (gradient_six hv hk).trans ((mul_le_mul_right h _).trans ?_)⟩
  rw [← mul_assoc,← ENNReal.ofReal_mul Sobolev.S₃_pos.le]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))) _

end Exponents

/-- One tolerance and one constant for all chart metrics, at `p = 3/2` with `p₁ = 3` and at
`p = 2` with `p₁ = 6`, so `p₁ = 3p/(3-p)`. -/
theorem second_derivative_bound : ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
    ∀ (g : Field Mat) (u f : Field ℝ) (p p₁ : ℝ≥0∞), Metric g →
      eLpNorm (fun x => (g x)⁻¹ - 1) ⊤ volume + eLpNorm (b g) 3 volume ≤ ENNReal.ofReal κ →
      ContDiff ℝ ∞ u → MemLp u 6 volume → MemLp (classicalGradient u) 2 volume →
      (p = 3/2 ∧ p₁ = 3 ∨ p = 2 ∧ p₁ = 6) → MemLp f p volume → Weak g u f →
      eLpNorm (hess u) p volume + eLpNorm (classicalGradient u) p₁ volume ≤
        ENNReal.ofReal C * eLpNorm f p volume := by
  have hK := K_pos
  refine ⟨(2*K)⁻¹,4*K,by positivity,by positivity,fun g u f p p₁ hg hs hu h₆ h₂ hp hf hw => ?_⟩
  have key : eLpNorm (hess u) p volume ≤ ENNReal.ofReal (2*K) * eLpNorm f p volume ∧
      eLpNorm (classicalGradient u) p₁ volume ≤ ENNReal.ofReal (2*K) * eLpNorm f p volume := by
    have hi : ((3/2 : ℝ≥0∞))⁻¹ ≠ ⊤ := by simp
    rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · haveI : ENNReal.HolderTriple 3 3 (3/2) := (triple_iff (by simp) (by simp) hi).mpr (by norm_num)
      haveI : ENNReal.HolderTriple 6 2 (3/2) := (triple_iff (by simp) (by simp) hi).mpr (by norm_num)
      haveI : ENNReal.HolderTriple 2 6 (3/2) := (triple_iff (by simp) (by simp) hi).mpr (by norm_num)
      refine limit (r := 6) (t := 2) hg ?_ (by norm_num) (by norm_num) hK hs
        (fun v hv hk => compact_half hv hk) hu h₆ h₂ hf hw
      rw [← three_halves]
      exact ENNReal.one_le_ofReal.mpr (by norm_num)
    · haveI : ENNReal.HolderTriple 3 6 2 := (triple_iff (by simp) (by simp) (by simp)).mpr (by norm_num)
      exact limit (r := ⊤) (t := 3) hg one_le_two (by norm_num) (by norm_num) hK hs
        (fun v hv hk => compact_two hv hk) hu h₆ h₂ hf hw
  refine (add_le_add key.1 key.2).trans (le_of_eq ?_)
  rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

/-- The threshold `κ_*`, fixed once for all later uses. -/
def κ₀ : ℝ := second_derivative_bound.choose

/-- The constant of the two estimates below the threshold `κ₀`. -/
def C₀ : ℝ := second_derivative_bound.choose_spec.choose

theorem κ₀_pos : 0 < κ₀ := second_derivative_bound.choose_spec.choose_spec.1

theorem C₀_pos : 0 < C₀ := second_derivative_bound.choose_spec.choose_spec.2.1

/-- The `κ_*` bound for the coefficients of a chart metric. -/
def Small (g : Field Mat) : Prop :=
  eLpNorm (fun x => (g x)⁻¹ - 1) ⊤ volume + eLpNorm (b g) 3 volume ≤ ENNReal.ofReal κ₀

/-- The two estimates with the fixed constants. -/
theorem estimate {g : Field Mat} {u f : Field ℝ} {p p₁ : ℝ≥0∞} (hg : Metric g) (hs : Small g)
    (hu : ContDiff ℝ ∞ u) (h₆ : MemLp u 6 volume) (h₂ : MemLp (classicalGradient u) 2 volume)
    (hp : p = 3/2 ∧ p₁ = 3 ∨ p = 2 ∧ p₁ = 6) (hf : MemLp f p volume) (hw : Weak g u f) :
    eLpNorm (hess u) p volume + eLpNorm (classicalGradient u) p₁ volume ≤
      ENNReal.ofReal C₀ * eLpNorm f p volume :=
  second_derivative_bound.choose_spec.choose_spec.2.2 g u f p p₁ hg hs hu h₆ h₂ hp hf hw

end Curvature.Elliptic.ScalarChart.Inverse
