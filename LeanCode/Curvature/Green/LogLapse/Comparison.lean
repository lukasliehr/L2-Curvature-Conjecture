import Curvature.Green.LogLapse.Bochner.Calculus
import Curvature.DivCurl.CompactParts
import Curvature.Calculus.PiecewiseIntegral

/-!
# Comparing lapse values on a small ball

In Step 3 of `st:global-maximal:lapse-W2`, a single nearly minimizing
C¹ path suffices. Integrating the logarithmic differential along it
compares any pair of points in the ball. The centre ensures that
the infimum is taken over a nonempty family.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green.LogLapse
open Harmonic (X)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {A r : ℝ} {w : M → ℝ} {x y : M}

/-- The gradient bound is used at every point of the path, including
points outside a ball on which the endpoint values will be compared. -/
theorem oscillation (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hA : 0 ≤ A)
    (hd : ∀ p, hg.differentialNorm w p ≤ A) (hxy : hg.edist x y < ENNReal.ofReal r) :
    |w y - w x| ≤ A * r := by
  obtain ⟨γ,hx,hy,hγ,hl⟩ := hg.exists_smooth_lt hxy
  have hc : ContDiffOn ℝ 1 (w ∘ γ) (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mp ((hw.of_le (by simp)).comp_contMDiffOn hγ)
  let t (i : ℕ) := (i:ℝ)
  have he := Piecewise.piecewise_integral (t := t) (N := 1) (w := w ∘ γ)
    (show t 0 = 0 by simp [t]) (show t 1 = 1 by simp [t])
    (fun i _ => by simp [t]) (fun i hi => by
      simpa only [show i = 0 by omega,zero_add,t,Nat.cast_zero,Nat.cast_one] using hc)
  have hi := hg.integrableOn_speed zero_le_one hγ
  rw [hg.elength_of_integrable hi] at hl
  have hlen : (∫ s in Icc (0:ℝ) 1, hg.speed γ s) ≤ r :=
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (integral_nonneg (hg.speed_nonneg γ))).mp hl).le
  have hb := he.2.2
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,Function.comp_apply,
    Function.comp_apply,hx,hy,Real.norm_eq_abs] at hb
  refine hb.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hlen hA))
  rw [← integral_const_mul]
  refine integral_mono_ae he.1.norm (hi.const_mul A) ?_
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (Piecewise.derivative_ae (w := w ∘ γ) (t := t) (N := 1))] with s hs hder
  have hγ' := (hγ.contMDiffAt (Icc_mem_nhds hs.1 hs.2)).mdifferentiableAt one_ne_zero
  have eq : deriv (w ∘ γ) s =
      mvfderiv I w (γ s) (mfderiv 𝓘(ℝ) I γ s 1) := by
    have H := mfderiv_comp s (hw.mdifferentiable (by simp) _) hγ'
    rw [mfderiv_eq_fderiv] at H
    exact DFunLike.congr_fun H 1
  change ‖Piecewise.derivative (w ∘ γ) t 1 s‖ ≤ _
  rw [hder,eq,Real.norm_eq_abs,hg.speed_eq]
  exact (DivCurl.differential_bound hg _ _ _).trans
    (mul_le_mul_of_nonneg_right (hd _) (Real.sqrt_nonneg _))

variable [T2Space M] {n : M → ℝ}

theorem comparison (hn : ContMDiff I 𝓘(ℝ) ∞ n) (hp : ∀ x, 0 < n x)
    {A ρ : ℝ} (hA : 0 ≤ A) (hρ : 0 < ρ)
    (hd : ∀ x, hg.differentialNorm (Real.log ∘ n) x ≤ A) (p : M) :
    (⨆ x ∈ hg.spatialBall p (ρ/8), n x) ≤
      Real.exp (A * ρ/4) * (⨅ x : hg.spatialBall p (ρ/8), n x.val) := by
  let B := hg.spatialBall p (ρ/8)
  have hr : 0 < ρ/8 := by positivity
  have hmem : p ∈ B := by
    letI : EMetricSpace M := hg.emetric
    change hg.edist p p < ENNReal.ofReal (ρ/8)
    rw [show hg.edist p p = 0 from edist_self p]
    exact ENNReal.ofReal_pos.mpr hr
  letI : Nonempty B := ⟨⟨p,hmem⟩⟩
  have hlow : 0 ≤ ⨅ x : B, n x.val := le_ciInf fun x => (hp x.val).le
  have hpos := Real.exp_pos (A * ρ/4)
  have hb := mul_nonneg hpos.le hlow
  refine Real.iSup_le (fun x => Real.iSup_le (fun hx => ?_) hb) hb
  refine (div_le_iff₀' hpos).mp (le_ciInf fun y => (div_le_iff₀' hpos).mpr ?_)
  have he : hg.edist y.val x < ENNReal.ofReal (ρ/4) := by
    have h₁ : hg.edist y.val p < ENNReal.ofReal (ρ/8) := by
      rw [hg.edist_comm]
      exact y.property
    have h₂ : hg.edist p x < ENNReal.ofReal (ρ/8) := hx
    rw [show ρ/4 = ρ/8 + ρ/8 by ring,ENNReal.ofReal_add hr.le hr.le]
    exact (hg.edist_triangle y.val p x).trans_lt (ENNReal.add_lt_add h₁ h₂)
  have hw := (le_abs_self _).trans (oscillation hg (smooth_log hn hp) hA hd he)
  rw [← Real.exp_log (hp x), ← Real.exp_log (hp y.val),← Real.exp_add,Real.exp_le_exp]
  simp only [Function.comp_apply] at hw
  linarith

end Curvature.Green.LogLapse
