import Curvature.AngularCutoff.Weights
import Curvature.TransportCap.Charts
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Cutoff balls and polynomial weights

Lemma `st:fm139-1:cutoff`. The comparison of the metric in both coordinate systems bounds the
derivative of `x ↦ y(t,x)` by `K`. Hence the part of a face over `{|x| ≤ 2R}` lies over a disk of
radius `2KR` in the labels, where the area density is at most `K`. The weights are products of a
power of `b` with the two polynomials of `AngularCutoff.Weights`.
-/

open Filter Set Module MeasureTheory Metric
open scoped ContDiff Manifold Topology ENNReal Real
noncomputable section

namespace Curvature.TransportCap

open Angular (Space)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab

namespace SliceChart

variable {J : Time.Domain} {D : NormalSlab J Space Space} {v : ℝ × Space → ℝ} {K t : ℝ}
    (c : SliceChart D v K)

/-- The derivative of the labels in the directions of the slice. -/
theorem label_derivative (hv : ContDiff ℝ ∞ fun q : Space => v (t,q)) (ht : t ∈ J.carrier)
    (q V : Space) : fderiv ℝ (c.x t) (v (t,q),c.y t q)
      (fderiv ℝ (fun q : Space => v (t,q)) q V,fderiv ℝ (c.y t) q V) = V := by
  have h1 : HasFDerivAt (fun q => (v (t,q),c.y t q))
      ((fderiv ℝ (fun q : Space => v (t,q)) q).prod (fderiv ℝ (c.y t) q)) q :=
    ((hv.differentiable (by simp) q).hasFDerivAt).prodMk
      (((c.smooth_y t ht).differentiable (by simp) q).hasFDerivAt)
  have h2 := (((c.smooth_x t ht).differentiable (by simp) (v (t,q),c.y t q)).hasFDerivAt).comp q h1
  have h3 : (c.x t ∘ fun q => (v (t,q),c.y t q)) = id := funext fun q => c.left t ht q
  rw [h3] at h2
  exact congrArg (fun L : Space →L[ℝ] Space => L V) (h2.unique (hasFDerivAt_id q))

include c in
/-- A function which is a coordinate has a nonzero slice gradient. -/
theorem regular (hv : SmoothFunction J Space v) : Regular D v where
  smooth := hv
  gradient p hp h0 := by
    have hs : ContDiff ℝ ∞ fun q : Space => v (p.1,q) :=
      (PositivePhase.slice_smooth hv hp).contDiff
    let z : ℝ × Plane := (v p,c.y p.1 p.2)
    have hx : c.x p.1 z = p.2 := c.left p.1 hp p.2
    let V : Space := fderiv ℝ (c.x p.1) z (1,0)
    have h1 : HasFDerivAt (fun z => v (p.1,c.x p.1 z))
        ((fderiv ℝ (fun q : Space => v (p.1,q)) p.2).comp (fderiv ℝ (c.x p.1) z)) z := by
      have h := (hs.differentiable (by simp) (c.x p.1 z)).hasFDerivAt.comp z
        (((c.smooth_x p.1 hp).differentiable (by simp) z).hasFDerivAt)
      rwa [hx] at h
    have h2 : (fun z => v (p.1,c.x p.1 z)) = Prod.fst := funext fun z => c.level p.1 hp z
    rw [h2] at h1
    have h3 : fderiv ℝ (fun q : Space => v (p.1,q)) p.2 V = 1 :=
      congrArg (fun L : ℝ × Plane →L[ℝ] ℝ => L (1,0)) (h1.unique hasFDerivAt_fst)
    have h4 := D.grad_pair hp v V
    have h5 : D.slice p (D.grad p v) V = 0 :=
      (congrArg (fun w : Space => D.slice p w V) h0).trans
        (congrArg (fun L : Space →L[ℝ] ℝ => L V) (map_zero (D.slice p)))
    have h7 : mvfderiv 𝓘(ℝ,Space) (fun q : Space => v (p.1,q)) p.2 =
        fderiv ℝ (fun q : Space => v (p.1,q)) p.2 := by
      rw [mvfderiv,mfderiv_eq_fderiv]
      rfl
    have h6 : D.slice p (D.grad p v) V = fderiv ℝ (fun q : Space => v (p.1,q)) p.2 V :=
      h4.trans (congrArg (fun L : Space →L[ℝ] ℝ => L V) h7)
    exact one_ne_zero (h3.symm.trans (h6.symm.trans h5))

/-- The labels are Lipschitz with the constant `K` on every slice. -/
theorem label_lipschitz (hD : Compared D K) (hv : ContDiff ℝ ∞ fun q : Space => v (t,q))
    (ht : t ∈ J.carrier) (x x' : Space) : ‖c.y t x - c.y t x'‖ ≤ K * ‖x - x'‖ := by
  have hK : 0 < K := zero_lt_one.trans_le (hD.one_le ht)
  have hd (q : Space) : ‖fderiv ℝ (c.y t) q‖ ≤ K := by
    refine ContinuousLinearMap.opNorm_le_bound _ hK.le fun V => ?_
    have h1 := (c.label t ht (v (t,q),c.y t q)
      (fderiv ℝ (fun q : Space => v (t,q)) q V,fderiv ℝ (c.y t) q V)).1
    rw [c.label_derivative hv ht q V,c.left t ht q] at h1
    have h2 := (hD (t,q) ht V).2
    have h3 : K⁻¹ * ‖fderiv ℝ (c.y t) q V‖ ^ 2 ≤ K * ‖V‖ ^ 2 := by
      refine le_trans ?_ (h1.trans h2)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (inv_pos.mpr hK).le
    have h4 : ‖fderiv ℝ (c.y t) q V‖ ^ 2 ≤ (K * ‖V‖) ^ 2 := by
      have h5 := mul_le_mul_of_nonneg_left h3 hK.le
      rw [← mul_assoc,mul_inv_cancel₀ hK.ne',one_mul] at h5
      exact h5.trans_eq (by ring)
    exact le_of_sq_le_sq h4 (by positivity)
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun q _ => (c.smooth_y t ht).differentiable (by simp) q) (fun q _ => hd q) convex_univ
    (mem_univ x') (mem_univ x)

include c in
/-- The section of a ball has area at most `4πK³R²` in every slice. -/
theorem section_ball (hD : Compared D K) (h : Regular D v) (ht : t ∈ J.carrier) (s : ℝ) {R : ℝ}
    (hR : 0 ≤ R) : area D v t s {x | ‖x‖ ≤ 2 * R} ≤ ENNReal.ofReal (4 * π * K ^ 3 * R ^ 2) := by
  have hK1 := hD.one_le ht
  have hK : 0 < K := zero_lt_one.trans_le hK1
  have hv : ContDiff ℝ ∞ fun q : Space => v (t,q) :=
    (PositivePhase.slice_smooth h.smooth ht).contDiff
  have hB : MeasurableSet {x : Space | ‖x‖ ≤ 2 * R} := measurableSet_le measurable_norm
    measurable_const
  let A : Set Plane := closedBall (c.y t 0) (2 * K * R)
  rw [← lintegral_indicator_one hB,c.lintegral_section h ht s (measurable_one.indicator hB)]
  calc ∫⁻ y : Plane, ENNReal.ofReal (c.areaDensity t (s,y)) *
        {x : Space | ‖x‖ ≤ 2 * R}.indicator 1 (c.x t (s,y))
      ≤ ∫⁻ y : Plane, A.indicator (fun _ => ENNReal.ofReal K) y := by
        refine lintegral_mono fun y => ?_
        by_cases hy : c.x t (s,y) ∈ {x : Space | ‖x‖ ≤ 2 * R}
        · have h1 : y ∈ A := by
            have h2 := c.label_lipschitz hD hv ht (c.x t (s,y)) 0
            rw [c.right t ht,sub_zero] at h2
            rw [mem_closedBall,dist_eq_norm]
            refine h2.trans ?_
            calc K * ‖c.x t (s,y)‖ ≤ K * (2 * R) := mul_le_mul_of_nonneg_left hy hK.le
              _ = _ := by ring
          rw [indicator_of_mem hy,indicator_of_mem h1,Pi.one_apply,mul_one]
          exact ENNReal.ofReal_le_ofReal (c.areaDensity_bounds hK1 ht _).2
        · rw [indicator_of_notMem hy,mul_zero]
          exact zero_le
    _ = ENNReal.ofReal K * volume A := lintegral_indicator_const measurableSet_closedBall _
    _ = _ := by
        rw [show volume A = _ from EuclideanSpace.volume_closedBall_fin_two _ _,
          ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hK.le]
        congr 1
        ring

end SliceChart

/-- The first assertion of Lemma `st:fm139-1:cutoff`, with `C = 4πK³`. -/
theorem SliceChart.face_ball {S : ℝ} {hS : 0 < S}
    {D : NormalSlab (Time.Domain.closedInterval hS) Space Space} {v : ℝ × Space → ℝ} {K : ℝ}
    (c : SliceChart D v K) (hD : Compared D K)
    (hv : SmoothFunction (Time.Domain.closedInterval hS) Space v) (s : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    face D v s {p | ‖p.2‖ ≤ 2 * R} ≤ ENNReal.ofReal (4 * π * K ^ 3 * R ^ 2 * S) := by
  have h : Regular D v := c.regular hv
  have hB : MeasurableSet {p : ℝ × Space | ‖p.2‖ ≤ 2 * R} :=
    measurableSet_le measurable_snd.norm measurable_const
  have hB' : MeasurableSet {x : Space | ‖x‖ ≤ 2 * R} := measurableSet_le measurable_norm
    measurable_const
  have hK : 0 ≤ K := zero_le_one.trans (hD.one_le (t := 0) ⟨le_rfl,hS.le⟩)
  rw [← lintegral_indicator_one hB,lintegral_face h (measurable_one.indicator hB)]
  calc ∫⁻ t in Icc 0 S, ∫⁻ x, {p : ℝ × Space | ‖p.2‖ ≤ 2 * R}.indicator 1 (t,x) ∂area D v t s
      ≤ ∫⁻ _ in Icc 0 S, ENNReal.ofReal (4 * π * K ^ 3 * R ^ 2) := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        refine Eq.trans_le ?_ (c.section_ball hD h ht s hR)
        rw [← lintegral_indicator_one hB']
        rfl
    _ = _ := by
        rw [setLIntegral_const,Real.volume_Icc,sub_zero,← ENNReal.ofReal_mul (by positivity)]

namespace Weights

/-- The weights `b^v φ(b-1)` and `b^v (φ(b-1) + b φ'(b-1))` with `φ(s) = s^p`. -/
def lapse (v : ℝ) (p : ℕ) (b : ℝ) : ℝ := b ^ v * (b - 1) ^ p
def volume (v : ℝ) (p : ℕ) (b : ℝ) : ℝ := b ^ v * ((b - 1) ^ p + b * (p * (b - 1) ^ (p - 1)))

theorem power_le {b : ℝ} (hb : |b - 1| ≤ (1 / 64 : ℝ) / 2) (v : ℝ) :
    0 < b ∧ b ^ v ≤ 2 ^ |v| := by
  have h := abs_le.mp hb
  have h0 : 0 < b := by linarith [h.1]
  refine ⟨h0,?_⟩
  rw [Real.rpow_def_of_pos h0,Real.rpow_def_of_pos zero_lt_two]
  refine Real.exp_le_exp.mpr ?_
  have h1 : |Real.log b| ≤ Real.log 2 := by
    refine abs_le.mpr ⟨?_,Real.log_le_log h0 (by linarith [h.2])⟩
    rw [← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by norm_num; linarith [h.1])
  calc Real.log b * v ≤ |Real.log b * v| := le_abs_self _
    _ = |Real.log b| * |v| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (abs_nonneg v)

/-- The second assertion of Lemma `st:fm139-1:cutoff`. The constant depends on the set of powers
and not on the degree. -/
theorem bounds (V : Finset ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ v ∈ V, ∀ (p : ℕ) (b : ℝ),
    |b - 1| ≤ (1 / 64 : ℝ) / 2 → ∃ P Q : ℝ, HasDerivAt (lapse v p) P b ∧
      HasDerivAt (volume v p) Q b ∧ |lapse v p b| ≤ C * (1 / 64) ^ p ∧ |P| ≤ C * (1 / 64) ^ p ∧
        |volume v p b| ≤ C * (1 / 64) ^ p ∧ |Q| ≤ C * (1 / 64) ^ p := by
  obtain ⟨C₀,hC₀,h₀⟩ := AngularCutoff.Weights.powers
  let k (v : ℝ) : ℝ := (|v| * 2 ^ |v - 1| + 2 ^ |v|) * C₀
  have hk (v : ℝ) : 0 ≤ k v := by positivity
  refine ⟨1 + ∑ v ∈ V, k v,le_add_of_nonneg_right (Finset.sum_nonneg fun v _ => hk v),
    fun v hv p b hb => ?_⟩
  have hle : k v ≤ 1 + ∑ v ∈ V, k v :=
    (Finset.single_le_sum (fun v _ => hk v) hv).trans (le_add_of_nonneg_left zero_le_one)
  have hκ : (0:ℝ) ≤ (1/64) ^ p := by positivity
  obtain ⟨hb0,h1⟩ := power_le hb v
  have h2 := (power_le hb (v - 1)).2
  have h3 := h₀ p b hb
  obtain ⟨d1,d2,-⟩ := AngularCutoff.Weights.lapse_deriv p b
  have e1 (x : ℝ) : (AngularCutoff.Weights.lapse p).eval x = (x - 1) ^ p :=
    (AngularCutoff.Weights.lapse_eval p x).1
  have e2 (x : ℝ) : (AngularCutoff.Weights.volume p).eval x =
      (x - 1) ^ p + x * (p * (x - 1) ^ (p - 1)) := by
    rw [(AngularCutoff.Weights.lapse_deriv p x).2.2,e1,
      (AngularCutoff.Weights.lapse_eval p x).2.1]
  -- the bounds for a product of a power and a polynomial
  have main {A A' : ℝ} (hA : |A| ≤ C₀ * (1/64) ^ p) (hA' : |A'| ≤ C₀ * (1/64) ^ p) :
      |b ^ v * A| ≤ (1 + ∑ v ∈ V, k v) * (1/64) ^ p ∧
        |v * b ^ (v - 1) * A + b ^ v * A'| ≤ (1 + ∑ v ∈ V, k v) * (1/64) ^ p := by
    have p1 : |b ^ v * A| ≤ 2 ^ |v| * (C₀ * (1/64) ^ p) := by
      rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hb0.le v)]
      exact mul_le_mul h1 hA (abs_nonneg _) (by positivity)
    have p1' : |b ^ v * A'| ≤ 2 ^ |v| * (C₀ * (1/64) ^ p) := by
      rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hb0.le v)]
      exact mul_le_mul h1 hA' (abs_nonneg _) (by positivity)
    have p2 : |v * b ^ (v - 1) * A| ≤ |v| * 2 ^ |v - 1| * (C₀ * (1/64) ^ p) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg hb0.le (v - 1))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (abs_nonneg v)) hA (abs_nonneg _)
        (by positivity)
    have hs : (|v| * 2 ^ |v - 1| + 2 ^ |v|) * (C₀ * (1/64) ^ p) ≤
        (1 + ∑ v ∈ V, k v) * (1/64) ^ p := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hle hκ
    constructor
    · refine p1.trans (le_trans ?_ hs)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
    · refine (abs_add_le _ _).trans ((add_le_add p2 p1').trans (le_trans (le_of_eq ?_) hs))
      ring
  have hr : HasDerivAt (fun x : ℝ => x ^ v) (v * b ^ (v - 1)) b :=
    Real.hasDerivAt_rpow_const (.inl hb0.ne')
  have n1 := abs_nonneg ((AngularCutoff.Weights.lapse p).eval b)
  have n2 := abs_nonneg ((Polynomial.derivative (AngularCutoff.Weights.lapse p)).eval b)
  have n3 := abs_nonneg ((AngularCutoff.Weights.volume p).eval b)
  have n4 := abs_nonneg ((Polynomial.derivative (AngularCutoff.Weights.volume p)).eval b)
  obtain ⟨m1,m2⟩ := main (A := (AngularCutoff.Weights.lapse p).eval b)
    (A' := (Polynomial.derivative (AngularCutoff.Weights.lapse p)).eval b)
    (by linarith) (by linarith)
  obtain ⟨m3,m4⟩ := main (A := (AngularCutoff.Weights.volume p).eval b)
    (A' := (Polynomial.derivative (AngularCutoff.Weights.volume p)).eval b)
    (by linarith) (by linarith)
  have f1 : lapse v p = fun x => x ^ v * (AngularCutoff.Weights.lapse p).eval x :=
    funext fun x => by rw [lapse,e1]
  have f2 : volume v p = fun x => x ^ v * (AngularCutoff.Weights.volume p).eval x :=
    funext fun x => by rw [volume,e2]
  exact ⟨_,_,f1 ▸ hr.mul d1,f2 ▸ hr.mul d2,f1 ▸ m1,m2,f2 ▸ m3,m4⟩

end Weights

end Curvature.TransportCap
