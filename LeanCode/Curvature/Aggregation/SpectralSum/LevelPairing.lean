import Curvature.Aggregation.LevelEstimate.Theorem
import Curvature.Aggregation.SpectralSum.LevelMeasure

/-!
# The pairing at a fixed angle

For Lemma `st:fd147-1:localized-pairing`, the second pairing at a fixed angle `ω`. Let `w` be a
smooth amplitude with own norm `M`, let `q_j ∈ L²([2^j,2^{j+1}))` and
`F_j(v) = ∫ e^{iλv} q_j(λ) dλ`, and let the tests `G_j` be `C¹` in space with compact spatial
support. In the transported labels
`∫ F_j(u_ω) w conj(G_j) dV₀ = ∫ F_j(v) ∫ W(v,z) conj(s_j(v,z)) dz dv` with `z = (t,y)`, `W = bJw`
and `s_j = G_j ∘ x`. The level estimate with `‖W(v,·)‖ ≤ 2KM` and `|∂_v s_j| ≤ K|D_xG_j|` gives
`|∑_j ∫ F_j(u_ω) w conj(G_j) dV₀| ≤ C M (∑_j‖q_j‖²)^{1/2}
  (‖max_j|G_j|‖² + ∑_j 4^{-j}‖D_xG_j‖²)^{1/2}`,
where `C` depends only on the metric constant `K` of the fixed choices.
-/

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ENNReal Real Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open SpectralSum
open TransportCap (Plane square_norm)

namespace SpectralSum

/-- The synthesis of a square integrable function on a bounded band is continuous in the level. -/
theorem band_phase_continuous {q : ℝ → ℂ} {a b : ℝ} (hq : MemLp q 2 (volume.restrict (Ico a b))) :
    Continuous fun v : ℝ => ∫ l in Ico a b, Complex.exp (Complex.I * ↑(l * v)) * q l := by
  have h1 : Integrable q (volume.restrict (Ico a b)) := hq.integrable one_le_two
  refine continuous_of_dominated (bound := fun l => ‖q l‖) (fun v => ?_)
    (fun v => .of_forall fun l => ?_) h1.norm (.of_forall fun l => ?_)
  · have h2 : Continuous fun l : ℝ => Complex.exp (Complex.I * ↑(l * v)) := by fun_prop
    exact h2.aestronglyMeasurable.mul h1.1
  · rw [norm_mul,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,one_mul]
  · fun_prop

end SpectralSum

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

namespace SignedPrefix

section Tests

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η) (θ : Sphere)
    {G : ℕ → ℝ × Space → ℂ} (n : ℕ)

/-- The norms of the tests in the transported labels cost at most `2K⁵` in the squares. -/
theorem level_tests (hG : ∀ j ∈ Finset.range (n + 1), SpaceC1 S (G j)) :
    eLpNorm (fun q => ⨆ j ∈ Finset.range (n + 1), ‖G j (X.levelMap θ q)‖ₑ) 2 (levelMeasure S) ^ 2 +
        ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (ScalarSmoothing.len j ^ 2) *
          eLpNorm (fun q => spaceD (G j) (X.levelMap θ q) (X.levelSpeed θ q)) 2
            (levelMeasure S) ^ 2 ≤
      ENNReal.ofReal (2 * C.K ^ 5) *
        (eLpNorm (fun x => ⨆ j ∈ Finset.range (n + 1), ‖G j x‖ₑ) 2 (slabMeasure S) ^ 2 +
          ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (ScalarSmoothing.len j ^ 2) *
            eLpNorm (cartSlope (G j)) 2 (slabMeasure S) ^ 2) := by
  have hK1 := C.one_le_K
  have hK : 0 ≤ C.K := zero_le_one.trans hK1
  have hm : AEMeasurable (fun x => ⨆ j ∈ Finset.range (n + 1), ‖G j x‖ₑ) (slabMeasure S) :=
    AEMeasurable.biSup _ (Finset.countable_toSet _) fun j hj =>
      (ScalarSmoothing.slab_measurable (hG j hj).continuousOn).enorm
  have h1 := X.level_norm_le θ hm.aestronglyMeasurable
  have h2 (j) (hj : j ∈ Finset.range (n + 1)) :
      eLpNorm (fun q => spaceD (G j) (X.levelMap θ q) (X.levelSpeed θ q)) 2 (levelMeasure S) ^ 2 ≤
        ENNReal.ofReal (2 * C.K ^ 5) * eLpNorm (cartSlope (G j)) 2 (slabMeasure S) ^ 2 := by
    have h3 : eLpNorm (fun q => spaceD (G j) (X.levelMap θ q) (X.levelSpeed θ q)) 2
        (levelMeasure S) ^ 2 ≤ ENNReal.ofReal (C.K ^ 2) *
          eLpNorm (fun q => cartSlope (G j) (X.levelMap θ q)) 2 (levelMeasure S) ^ 2 := by
      rw [square_norm,square_norm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun q => ?_
      have h4 := X.level_derivative_le θ (G j) q
      have h5 := cartSlope_nonneg (G j) (X.levelMap θ q)
      dsimp only
      rw [Real.enorm_of_nonneg h5,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_pow h5,← ENNReal.ofReal_mul (sq_nonneg _),← mul_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h4 2)
    refine h3.trans ((mul_le_mul_right (X.level_norm_le θ
      (ScalarSmoothing.slope_measurable (hG j hj))) _).trans_eq ?_)
    rw [← mul_assoc,← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 2
    ring
  rw [mul_add,Finset.mul_sum]
  refine add_le_add (h1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
    (Finset.sum_le_sum fun j hj => ?_)
  · have h6 := pow_le_pow_right₀ hK1 (show 3 ≤ 5 by norm_num)
    linarith
  · refine (mul_le_mul_right (h2 j hj) _).trans_eq ?_
    ring

end Tests

/-- **The pairing at a fixed angle.** The constant depends only on the fixed choices. It is chosen
before the prefix, the amplitude, the angle, the number of shells, the tests and the spectral
functions. -/
theorem level_pairing (C : PrefixChoices p) : ∃ Cl : ℝ, 0 ≤ Cl ∧
    ∀ {S η : ℝ} (X : SignedPrefix C S η) {w : ℝ × Space → Sphere → ℝ} {M : ℝ}, X.Own w M →
    ∀ (θ : Sphere) (n : ℕ) (G : ℕ → ℝ × Space → ℂ) (q : ℕ → ℝ → ℂ),
    (∀ j ∈ Finset.range (n + 1), SpaceC1 S (G j) ∧ ScalarSmoothing.SpaceBounded S (G j)) →
    (∀ j ∈ Finset.range (n + 1),
      MemLp (q j) 2 (volume.restrict (Ico ((2:ℝ) ^ j) (2 ^ (j + 1))))) →
    ‖∑ j ∈ Finset.range (n + 1), ∫ x, (∫ l in Ico ((2:ℝ) ^ j) (2 ^ (j + 1)),
        Complex.exp (Complex.I * ↑(l * X.phase.u (x.1,x.2,θ))) * q j l) *
          (w x θ : ℂ) * conj (G j x) ∂X.dV₀‖ₑ ≤
      ENNReal.ofReal (Cl * M) * (∑ j ∈ Finset.range (n + 1),
        ∫⁻ l in Ico ((2:ℝ) ^ j) (2 ^ (j + 1)), ‖q j l‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
      (eLpNorm (fun x => ⨆ j ∈ Finset.range (n + 1), ‖G j x‖ₑ) 2 (slabMeasure S) ^ 2 +
        ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (ScalarSmoothing.len j ^ 2) *
          eLpNorm (cartSlope (G j)) 2 (slabMeasure S) ^ 2) ^ (1 / 2 : ℝ) := by
  have hK : 0 ≤ C.K := zero_le_one.trans C.one_le_K
  refine ⟨32 * √(3 * π) * (2 * C.K) * √(2 * C.K ^ 5),by positivity,
    fun {S η} X {w M} hw θ n G q hG hq => ?_⟩
  have hM := hw.nonneg
  have hr {j : ℕ} (hj : j ≤ n) : j ∈ Finset.range (n + 1) := Finset.mem_range_succ_iff.mpr hj
  have hs (j : ℕ) : (volume : Measure ℝ).restrict (Icc ((2:ℝ) ^ j) (2 ^ (j + 1))) =
      volume.restrict (Ico ((2:ℝ) ^ j) (2 ^ (j + 1))) :=
    (Measure.restrict_congr_set Ico_ae_eq_Icc).symm
  have h1 := LevelEstimate.level_estimate (S := S) (E := 2 * C.K * M) (by positivity) n
    (X.levelCoefficient_measurable θ hw.smooth) (X.levelCoefficient_norm θ hw)
    (s := fun j q => G j (X.levelMap θ q))
    (s' := fun j q => spaceD (G j) (X.levelMap θ q) (X.levelSpeed θ q))
    (fun j hj => (X.level_pull_continuous θ (hG j (hr hj)).1.continuousOn).continuousOn)
    (fun j hj => ((X.level_pull_continuous θ (hG j (hr hj)).1.derivative).clm_apply
      (X.levelSpeed_continuous θ)).continuousOn)
    (fun j hj v z _ => X.level_hasDerivAt θ (hG j (hr hj)).1 v z)
    (fun j hj => by
      obtain ⟨R,hR⟩ := (hG j (hr hj)).2
      obtain ⟨R',hR'⟩ := X.levels_bounded θ R
      refine ⟨R',fun v z _ h => hR _ (X.levelMap_time θ (v,z)) (not_le.mp fun h' => ?_)⟩
      obtain ⟨h2,h3⟩ := hR' (v,z) h'
      exact h.elim (not_lt.mpr h2) (not_lt.mpr h3))
    (q := q) (fun j hj => by rw [hs]; exact hq j (hr hj))
  have h2 : ∑ j ∈ Finset.range (n + 1), ∫ x, (∫ l in Ico ((2:ℝ) ^ j) (2 ^ (j + 1)),
        Complex.exp (Complex.I * ↑(l * X.phase.u (x.1,x.2,θ))) * q j l) *
          (w x θ : ℂ) * conj (G j x) ∂X.dV₀ =
      ∑ j ∈ Finset.range (n + 1), ∫ v : ℝ, (∫ l in Icc ((2:ℝ) ^ j) (2 ^ (j + 1)),
        Complex.exp (Complex.I * l * v) * q j l) * ∫ z, X.levelCoefficient θ w (v,z) *
          conj (G j (X.levelMap θ (v,z))) ∂labelMeasure S := by
    refine Finset.sum_congr rfl fun j hj => ?_
    refine (X.level_integral θ (band_phase_continuous (hq j hj)) hw.smooth
      (hG j hj).1.continuousOn (hG j hj).2).trans ?_
    refine integral_congr_ae (.of_forall fun v => ?_)
    dsimp only
    rw [hs j]
    refine congrArg (· * _) (integral_congr_ae (.of_forall fun l => ?_))
    dsimp only
    rw [Complex.ofReal_mul,mul_assoc]
  have h3 : ∑ j ∈ Finset.range (n + 1),
      eLpNorm (q j) 2 (volume.restrict (Icc ((2:ℝ) ^ j) (2 ^ (j + 1)))) ^ 2 =
        ∑ j ∈ Finset.range (n + 1), ∫⁻ l in Ico ((2:ℝ) ^ j) (2 ^ (j + 1)), ‖q j l‖ₑ ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [hs,square_norm]
  have h4 := ENNReal.rpow_le_rpow (X.level_tests θ n fun j hj => (hG j hj).1)
    (show (0:ℝ) ≤ 1 / 2 by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),← Real.sqrt_eq_rpow] at h4
  rw [h2]
  refine h1.trans ?_
  rw [h3]
  refine (mul_le_mul_right h4 _).trans_eq ?_
  rw [show 32 * √(3 * π) * (2 * C.K) * √(2 * C.K ^ 5) * M =
    32 * √(3 * π) * (2 * C.K * M) * √(2 * C.K ^ 5) by ring,
    ENNReal.ofReal_mul (q := √(2 * C.K ^ 5)) (by positivity)]
  ring

end SignedPrefix

end Curvature.Aggregation
