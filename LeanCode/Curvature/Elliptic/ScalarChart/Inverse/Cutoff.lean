import Curvature.Elliptic.ScalarChart.Inverse.Chart

/-!
# Cutoff norms and the limit on the whole space

Third part of Lemma `st:preliminaries:reference-initial:inverse`. The derivatives of the
dilated cutoffs tend to zero in the four Lebesgue norms of the commutator. The estimate for
compact tests then passes to the given solution by Fatou.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Elliptic.ScalarChart.Inverse

open Sobolev (classicalGradient axis S₃)
open RadialCutoff (c₀ c₀_ge)

/-- The cutoff at the integer radius `n+1`. -/
def χ (n : ℕ) : Field ℝ := CZ.Cut.χ ((n:ℝ)+1)

theorem radius_pos (n : ℕ) : 0 < (n:ℝ)+1 := by positivity

theorem χ_smooth (n : ℕ) : ContDiff ℝ ∞ (χ n) := CZ.Cut.smooth (radius_pos n)

theorem χ_support (n : ℕ) : HasCompactSupport (χ n) := CZ.Cut.compact (radius_pos n)

theorem hess_eq (n : ℕ) (x : Point) : hess (χ n) x = Extension.Ball.Density.D₂ (χ n) x := by
  have hc := (χ_smooth n).fderiv_right (m := ∞) (by simp)
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  rw [hess_entry (χ_smooth n)]
  have hd := (hc.differentiable (by simp) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const (axis j : Point) x)
  refine (DFunLike.congr_fun hd.fderiv (axis i)).trans ?_
  simp [Extension.Ball.Density.D₂,Extension.Ball.Density.second,Extension.Ball.Density.first]

theorem jets (n : ℕ) (x : Point) : ‖classicalGradient (χ n) x‖ ≤ c₀ * (((n:ℝ)+1)⁻¹) ^ 1 ∧
    ‖hess (χ n) x‖ ≤ c₀ * (((n:ℝ)+1)⁻¹) ^ 2 := by
  have h := RadialCutoff.jet_bounds (by decide : 3 ≤ 3) (radius_pos n)
    (by linarith [radius_pos n] : (n:ℝ)+1 < 2*((n:ℝ)+1)) (0:Point) x
  rw [show 2*((n:ℝ)+1)-((n:ℝ)+1) = (n:ℝ)+1 by ring] at h
  rw [hess_eq,pow_one]
  exact h

theorem jets_outer (n : ℕ) {x : Point} (hx : x ∉ closedBall (0:Point) (2*((n:ℝ)+1))) :
    classicalGradient (χ n) x = 0 ∧ hess (χ n) x = 0 := by
  have hx' : 2*((n:ℝ)+1) ≤ ‖x‖ := by
    rw [mem_closedBall_zero_iff,not_le] at hx
    exact hx.le
  have h := RadialCutoff.jets_zero (CZ.Cut.outer (radius_pos n) hx')
  rw [hess_eq]
  exact h

section Decay

variable {E : Type*} [NormedAddCommGroup E] {F : ℕ → Point → E} {c : ℝ} {j : ℕ} {q : ℝ≥0∞}

/-- A family of size `R⁻ʲ` on the balls of radius `2R` tends to zero in `L^q` for `3/q < j`. -/
theorem tendsto_decay (hF : ∀ (n : ℕ) x, ‖F n x‖ ≤ c * (((n:ℝ)+1)⁻¹) ^ j)
    (h₀ : ∀ (n : ℕ) x, x ∉ closedBall (0:Point) (2*((n:ℝ)+1)) → F n x = 0) (_ : 0 ≤ c)
    (hq : 3 * q.toReal⁻¹ < j) : Tendsto (fun n => eLpNorm (F n) q volume) atTop (𝓝 0) := by
  set s := q.toReal⁻¹ with hs
  have hs₀ : 0 ≤ s := inv_nonneg.mpr ENNReal.toReal_nonneg
  let β := volume (ball (0:Point) 1)
  have hβ : β ≠ ⊤ := measure_ball_lt_top.ne
  have hb (n : ℕ) : eLpNorm (F n) q volume ≤
      β ^ s * ENNReal.ofReal (c * 8 ^ s * ((n:ℝ)+1) ^ (-((j:ℝ) - 3*s))) := by
    have hR := radius_pos n
    set R := (n:ℝ)+1
    have hsup : Function.support (F n) ⊆ closedBall (0:Point) (2*R) := fun x hx => by
      by_contra h
      exact hx (h₀ n x h)
    rw [← eLpNorm_restrict_eq_of_support_subset hsup]
    refine (eLpNorm_le_of_ae_bound (.of_forall (hF n))).trans (le_of_eq ?_)
    rw [Measure.restrict_apply_univ,Measure.addHaar_closedBall _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ hs₀,ENNReal.ofReal_rpow_of_nonneg (by positivity) hs₀,
      mul_comm (ENNReal.ofReal _),mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have hd : Module.finrank ℝ Point = 3 := by simp
    rw [hd,mul_pow,show (2:ℝ)^3 = 8 by norm_num,Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast R 3,← Real.rpow_mul hR.le,inv_pow,← Real.rpow_natCast R j,
      ← Real.rpow_neg hR.le,show -((j:ℝ)-3*s) = (3:ℕ)*s + -(j:ℝ) by push_cast; ring,
      Real.rpow_add hR]
    ring
  have ht : Tendsto (fun n : ℕ => β ^ s *
      ENNReal.ofReal (c * 8 ^ s * ((n:ℝ)+1) ^ (-((j:ℝ) - 3*s)))) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n : ℕ => ((n:ℝ)+1) ^ (-((j:ℝ) - 3*s))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hq)).comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h₂ := ENNReal.tendsto_ofReal (h₁.const_mul (c * 8 ^ s))
    rw [mul_zero,ENNReal.ofReal_zero] at h₂
    have h₃ := ENNReal.Tendsto.const_mul (a := β ^ s) h₂ (.inr (ENNReal.rpow_ne_top_of_nonneg hs₀ hβ))
    rwa [mul_zero] at h₃
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) hb

end Decay

theorem gradient_decay {q : ℝ≥0∞} (hq : 3 * q.toReal⁻¹ < 1) :
    Tendsto (fun n => eLpNorm (classicalGradient (χ n)) q volume) atTop (𝓝 0) :=
  tendsto_decay (fun n x => (jets n x).1) (fun n _ hx => (jets_outer n hx).1)
    (zero_le_one.trans c₀_ge) (by exact_mod_cast hq)

theorem hess_decay {q : ℝ≥0∞} (hq : 3 * q.toReal⁻¹ < 2) :
    Tendsto (fun n => eLpNorm (hess (χ n)) q volume) atTop (𝓝 0) :=
  tendsto_decay (fun n x => (jets n x).2) (fun n _ hx => (jets_outer n hx).2)
    (zero_le_one.trans c₀_ge) (by exact_mod_cast hq)

/-- The cut functions agree with the solution on every ball eventually. -/
theorem eventually_germ (u : Field ℝ) (x : Point) :
    ∀ᶠ n : ℕ in atTop, (fun y => χ n y * u y) =ᶠ[𝓝 x] u := by
  obtain ⟨m,hm⟩ := exists_nat_ge ‖x‖
  filter_upwards [eventually_ge_atTop m] with n hn
  have hx : ‖x‖ ≤ (n:ℝ)+1 := by
    have : (m:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  filter_upwards [CZ.Cut.inner (radius_pos n) hx] with y hy
  rw [show χ n y = 1 from hy,one_mul]

end Curvature.Elliptic.ScalarChart.Inverse
