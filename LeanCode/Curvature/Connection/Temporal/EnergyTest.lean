import Curvature.Connection.Temporal.EnergyStep

/-!
# One energy test for two pairs of exponents

Lemma `st:fd040-2:exterior-paths`. Testing a divergence form equation with `z P(z)^(-θ)`,
`P(y) = τ² + y²`, bounds `P(z)^(-θ/2) Dz` in `L²` uniformly in `τ`. The limit `τ → 0` controls
`z` in `L^r`, `r = 6(1-θ)`, and Hölder on balls controls `Dz` in `L^q`, `1/q = 1/2 + θ/r`. The
two rows of exponents are `θ = 1/3` and `θ = 6/13`. Symmetry of the matrix field is not used.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Connection.Temporal.EnergyTest

open Sobolev (Domain classicalGradient Gradient S₃ S₃_pos)
open Elliptic (Mat)

/-- The energy inequality and the Sobolev inequality close. -/
theorem close_step {c S H A U θ : ℝ} (hc : 0 < c) (hS : 1 ≤ S) (hθ : θ ∈ Ioo (0:ℝ) (1/2))
    (hH : 0 ≤ H) (hA : 0 ≤ A) (hU : 0 ≤ U)
    (h₁ : c * U ^ 2 ≤ H * A ^ ((1 - 2*θ) / (1 - θ))) (h₂ : A ≤ S * U) :
    A ≤ (S ^ 2 / c * H) ^ (1 - θ) ∧ U ≤ (S ^ 2 / c * H) ^ (1 - θ) := by
  have hθ₁ : 0 < 1 - θ := by linarith [hθ.2]
  have hθ₂ : 0 < 1 - 2*θ := by linarith [hθ.2]
  have hK : 0 ≤ S ^ 2 / c * H := by positivity
  set e := (1 - 2*θ) / (1 - θ) with he
  have he₀ : 0 < e := div_pos hθ₂ hθ₁
  have hs : 0 ≤ S ^ 2 / c := by positivity
  have hA' : A ≤ (S ^ 2 / c * H) ^ (1 - θ) := by
    rcases hA.eq_or_lt with h | h
    · rw [← h]
      exact Real.rpow_nonneg hK _
    have h₃ : A ^ 2 ≤ S ^ 2 / c * H * A ^ e := by
      calc A ^ 2 ≤ (S * U) ^ 2 := pow_le_pow_left₀ hA h₂ 2
        _ = S ^ 2 / c * (c * U ^ 2) := by field_simp
        _ ≤ S ^ 2 / c * (H * A ^ e) := mul_le_mul_of_nonneg_left h₁ hs
        _ = _ := (mul_assoc _ _ _).symm
    have h₄ : A ^ 2 = A ^ (1 - θ)⁻¹ * A ^ e := by
      rw [← Real.rpow_add h,← Real.rpow_natCast]
      congr 1
      rw [he]
      push_cast
      field_simp
      ring
    rw [h₄] at h₃
    calc A = (A ^ (1 - θ)⁻¹) ^ (1 - θ) := by
          rw [← Real.rpow_mul hA,inv_mul_cancel₀ hθ₁.ne',Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hA _)
          (le_of_mul_le_mul_right h₃ (Real.rpow_pos_of_pos h _)) hθ₁.le
  refine ⟨hA',?_⟩
  have h₆ : A ^ e ≤ (S ^ 2 / c * H) ^ (1 - 2*θ) := by
    refine (Real.rpow_le_rpow hA hA' he₀.le).trans_eq ?_
    rw [← Real.rpow_mul hK,he,mul_div_cancel₀ _ hθ₁.ne']
  have h₇ : U ^ 2 ≤ S ^ 2 / c * H * A ^ e := by
    calc U ^ 2 = c⁻¹ * (c * U ^ 2) := by field_simp
      _ ≤ c⁻¹ * (H * A ^ e) := mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr hc.le)
      _ ≤ S ^ 2 / c * (H * A ^ e) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hH (Real.rpow_nonneg hA _))
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right (one_le_pow₀ hS) hc.le
      _ = _ := (mul_assoc _ _ _).symm
  refine (pow_le_pow_iff_left₀ hU (Real.rpow_nonneg hK _) two_ne_zero).mp
    ((h₇.trans (mul_le_mul_of_nonneg_left h₆ hK)).trans_eq ?_)
  rw [← Real.rpow_natCast ((S ^ 2 / c * H) ^ (1 - θ)) 2,← Real.rpow_mul hK]
  nth_rw 1 [← Real.rpow_one (S ^ 2 / c * H)]
  rw [← Real.rpow_add_of_nonneg hK zero_le_one hθ₂.le]
  congr 1
  push_cast
  ring

theorem damped_tendsto {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) (1/2)) (y : ℝ) :
    Tendsto (fun τ => ‖damped τ (θ/2) y‖ ^ (1 - θ)⁻¹) (𝓝 0) (𝓝 |y|) := by
  have hθ₁ : 0 < 1 - θ := by linarith [hθ.2]
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [damped,zero_mul,norm_zero,Real.zero_rpow (inv_ne_zero hθ₁.ne'),abs_zero]
    exact tendsto_const_nhds
  have h₀ : 0 < |y| := abs_pos.mpr hy
  have hc : Continuous fun τ => base τ y := by
    unfold base
    fun_prop
  have hb : Tendsto (fun τ => base τ y) (𝓝 0) (𝓝 (y ^ 2)) := by
    simpa [base] using hc.tendsto 0
  have h₁ := (hb.rpow_const (p := -(θ/2)) (.inl (by positivity))).const_mul y
  have h₂ := h₁.norm.rpow_const (p := (1 - θ)⁻¹) (.inr (by positivity))
  suffices he : |y| = ‖y * (y ^ 2) ^ (-(θ/2))‖ ^ (1 - θ)⁻¹ by
    rw [he]
    exact h₂
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity),← sq_abs,← Real.rpow_natCast,
    ← Real.rpow_mul h₀.le]
  nth_rw 2 [← Real.rpow_one |y|]
  rw [← Real.rpow_add h₀,← Real.rpow_mul h₀.le]
  nth_rw 1 [← Real.rpow_one |y|]
  congr 1
  push_cast
  field_simp
  ring

/-- The hypotheses of the energy test: an elliptic measurable matrix field and a smooth energy
function `z` with `∫ Q Dz·Dv = -∫ h v` for all compactly supported smooth `v`. -/
structure Tested (ℓ L : ℝ) (Q : Domain 3 → Mat) (z h : Domain 3 → ℝ) : Prop where
  pos : 0 < ℓ
  measurable : ∀ i j, Measurable fun x => Q x i j
  lower : ∀ x (v : Domain 3), ℓ * ‖v‖ ^ 2 ≤ ⟪euclideanOperator (Q x) v,v⟫
  upper : ∀ x, ‖euclideanOperator (Q x)‖ ≤ L
  smooth : ContDiff ℝ ∞ z
  six : MemLp z 6 volume
  two : MemLp (classicalGradient z) 2 volume
  source : MemLp h (6/5) volume
  weak : ∀ v : Domain 3 → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
    ∫ x, ⟪euclideanOperator (Q x) (classicalGradient z x),classicalGradient v x⟫ =
      -∫ x, h x * v x

/-- The constant in the bound for one exponent. -/
def level (ℓ θ : ℝ) : ℝ := S₃ ^ 2 / (ℓ * (1 - 2*θ))

theorem one_le_S₃ : 1 ≤ S₃ := by
  rw [S₃,le_div_iff₀ (by positivity),one_mul]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩

variable {ℓ L : ℝ} {Q : Domain 3 → Mat} {z h : Domain 3 → ℝ} (E : Tested ℓ L Q z h) {θ : ℝ}
  (hθ : θ ∈ Ioo (0:ℝ) (1/2)) {p p' : ℝ≥0∞} (he : p⁻¹ + p'⁻¹ = 1⁻¹)
  (he' : p' * ENNReal.ofReal ((1 - 2*θ) / (1 - θ)) = 6) (hp : MemLp h p volume)
include E hθ he he' hp

/-- Both weighted norms are bounded uniformly in `τ`. -/
theorem uniform_bounds {τ : ℝ} (hτ : 0 < τ) :
    eLpNorm (fun x => damped τ (θ/2) (z x)) 6 volume ≤
        (ENNReal.ofReal (level ℓ θ) * eLpNorm h p volume) ^ (1 - θ) ∧
      eLpNorm (weighted τ θ z) 2 volume ≤
        (ENNReal.ofReal (level ℓ θ) * eLpNorm h p volume) ^ (1 - θ) := by
  have hθ₁ : 0 < 1 - θ := by linarith [hθ.2]
  have hc : 0 < ℓ * (1 - 2*θ) := mul_pos E.pos (by linarith [hθ.2])
  have hl : 0 ≤ level ℓ θ := by
    unfold level
    positivity
  have hb := close_step hc one_le_S₃ hθ ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg (energy_step E.pos E.measurable E.lower E.upper E.smooth E.six E.two
      E.source E.weak hτ hθ he he' hp) (sobolev_step hτ hθ E.smooth E.six E.two)
  have hN : ENNReal.ofReal ((S₃ ^ 2 / (ℓ * (1 - 2*θ)) * (eLpNorm h p volume).toReal) ^ (1 - θ)) =
      (ENNReal.ofReal (level ℓ θ) * eLpNorm h p volume) ^ (1 - θ) := by
    rw [← level,← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hl ENNReal.toReal_nonneg) hθ₁.le,
      ENNReal.ofReal_mul hl,ENNReal.ofReal_toReal hp.2.ne]
  have m₆ := (damped_energy hτ (κ := θ/2) ⟨by linarith [hθ.1],by linarith [hθ.2]⟩ E.smooth E.six
    E.two).2.1
  rw [← hN]
  constructor
  · rw [← ENNReal.ofReal_toReal m₆.2.ne]
    exact ENNReal.ofReal_le_ofReal hb.1
  · rw [← ENNReal.ofReal_toReal (weighted_mem hτ hθ E.smooth E.two).2.ne]
    exact ENNReal.ofReal_le_ofReal hb.2

theorem value_bound {r : ℝ≥0∞} (hr : r * ENNReal.ofReal (1 - θ)⁻¹ = 6) :
    eLpNorm z r volume ≤ ENNReal.ofReal (level ℓ θ) * eLpNorm h p volume := by
  have hθ₁ : 0 < 1 - θ := by linarith [hθ.2]
  have hi : 0 < (1 - θ)⁻¹ := inv_pos.mpr hθ₁
  let τ (j : ℕ) : ℝ := 1 / ((j:ℝ) + 1)
  have hτ (j : ℕ) : 0 < τ j := Nat.one_div_pos_of_nat
  have hκ : θ/2 ∈ Icc (0:ℝ) (1/2) := ⟨by linarith [hθ.1],by linarith [hθ.2]⟩
  have hf (j : ℕ) : eLpNorm (fun x => ‖damped (τ j) (θ/2) (z x)‖ ^ (1 - θ)⁻¹) r volume ≤
      ENNReal.ofReal (level ℓ θ) * eLpNorm h p volume := by
    rw [eLpNorm_norm_rpow _ hi,hr]
    refine (ENNReal.rpow_le_rpow (uniform_bounds E hθ he he' hp (hτ j)).1 hi.le).trans_eq ?_
    rw [← ENNReal.rpow_mul,mul_inv_cancel₀ hθ₁.ne',ENNReal.rpow_one]
  have hl := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := r) (μ := volume)
    (f := fun (j : ℕ) x => ‖damped (τ j) (θ/2) (z x)‖ ^ (1 - θ)⁻¹)
    (fun j => ((damped_energy (hτ j) hκ E.smooth E.six E.two).1.continuous.norm.rpow_const
      fun _ => .inr hi.le).aestronglyMeasurable) (fun x => ‖z x‖) (.of_forall fun x =>
        (damped_tendsto hθ (z x)).comp tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [eLpNorm_norm] at hl
  exact hl.trans ((liminf_le_liminf (.of_forall hf)).trans_eq (liminf_const _))

theorem gradient_on {r s q : ℝ≥0∞} (hr : r * ENNReal.ofReal (1 - θ)⁻¹ = 6)
    (hs : s * ENNReal.ofReal θ = r) (hq : 2⁻¹ + s⁻¹ = q⁻¹) (h₁ : 1 ≤ r) (ht : r ≠ ⊤)
    {B : Set (Domain 3)} (hB : volume B ≠ ⊤) :
    eLpNorm (classicalGradient z) q (volume.restrict B) ≤
      ENNReal.ofReal (level ℓ θ) * eLpNorm h p volume := by
  have hθ₁ : 0 < 1 - θ := by linarith [hθ.2]
  have hz := value_bound E hθ he he' hp hr
  set N := ENNReal.ofReal (level ℓ θ) * eLpNorm h p volume with hN
  have hNt : N ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp.2.ne
  let c : ℝ≥0∞ := volume B ^ (1 / r.toReal)
  have hc : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hB
  have hb {τ : ℝ} (hτ : 0 < τ) : eLpNorm (classicalGradient z) q (volume.restrict B) ≤
      N ^ (1 - θ) * (ENNReal.ofReal τ * c + N) ^ θ := by
    have hW := weighted_mem hτ hθ E.smooth E.two
    have hm : AEStronglyMeasurable (fun x => ‖τ + |z x|‖ ^ θ) (volume.restrict B) :=
      ((continuous_const.add E.smooth.continuous.abs).norm.rpow_const
        fun _ => .inr hθ.1.le).aestronglyMeasurable
    have h₂ : eLpNorm (classicalGradient z) q (volume.restrict B) ≤
        eLpNorm (weighted τ θ z) 2 (volume.restrict B) *
          eLpNorm (fun x => ‖τ + |z x|‖ ^ θ) s (volume.restrict B) := by
      refine (eLpNorm_mono fun x => ?_).trans (holder_bound
        (B := fun (a : Gradient 3 ℝ) (b : ℝ) => b • a) hq
        (fun a b => ((norm_smul b a).trans (mul_comm _ _)).le) hW.1.restrict hm)
      have hP := base_pos hτ (z x)
      have hy : base τ (z x) ^ (θ/2) ≤ (τ + |z x|) ^ θ := by
        have h₃ : base τ (z x) ≤ (τ + |z x|) ^ 2 := by
          rw [base,← sq_abs (z x)]
          nlinarith [mul_nonneg hτ.le (abs_nonneg (z x))]
        refine (Real.rpow_le_rpow hP.le h₃ (by linarith [hθ.1])).trans_eq ?_
        rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
        congr 1
        push_cast
        ring
      rw [norm_smul,weighted,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖τ + |z x|‖ ^ θ),
        Real.norm_of_nonneg (by positivity : 0 ≤ τ + |z x|),
        Real.norm_of_nonneg (Real.rpow_nonneg hP.le _),← mul_assoc]
      refine le_mul_of_one_le_left (norm_nonneg _) ?_
      calc 1 = base τ (z x) ^ (θ/2) * base τ (z x) ^ (-(θ/2)) := by
            rw [← Real.rpow_add hP,add_neg_cancel,Real.rpow_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg hP.le _)
    rw [eLpNorm_norm_rpow _ hθ.1,hs] at h₂
    refine h₂.trans (mul_le_mul' ((eLpNorm_restrict_le _ _ _ _).trans
      (uniform_bounds E hθ he he' hp hτ).2) (ENNReal.rpow_le_rpow ?_ hθ.1.le))
    refine (eLpNorm_add_le (f := fun _ => τ) (g := fun x => |z x|) aestronglyMeasurable_const
      E.smooth.continuous.abs.aestronglyMeasurable h₁).trans (add_le_add ?_ ?_)
    · rw [eLpNorm_const' _ (zero_lt_one.trans_le h₁).ne' ht,Measure.restrict_apply_univ,
        Real.enorm_of_nonneg hτ.le]
    · refine le_trans (eLpNorm_restrict_le _ _ _ _) (le_of_eq_of_le ?_ hz)
      exact eLpNorm_norm (f := z)
  have hl : Tendsto (fun j : ℕ => N ^ (1 - θ) *
      (ENNReal.ofReal (1 / ((j:ℝ) + 1)) * c + N) ^ θ) atTop (𝓝 N) := by
    have h₀ := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [ENNReal.ofReal_zero] at h₀
    have h₂ := (ENNReal.Tendsto.mul_const h₀ (.inr hc)).add_const N
    rw [zero_mul,zero_add] at h₂
    have h₃ := ENNReal.Tendsto.const_mul (a := N ^ (1 - θ))
      ((ENNReal.continuous_rpow_const (y := θ)).tendsto N |>.comp h₂)
      (.inr (ENNReal.rpow_ne_top_of_nonneg hθ₁.le hNt))
    rwa [← ENNReal.rpow_add_of_nonneg _ _ hθ₁.le hθ.1.le,sub_add_cancel,ENNReal.rpow_one] at h₃
  exact ge_of_tendsto' hl fun j => hb Nat.one_div_pos_of_nat

theorem gradient_bound {r s q : ℝ≥0∞} (hr : r * ENNReal.ofReal (1 - θ)⁻¹ = 6)
    (hs : s * ENNReal.ofReal θ = r) (hq : 2⁻¹ + s⁻¹ = q⁻¹) (h₁ : 1 ≤ r) (ht : r ≠ ⊤) :
    eLpNorm (classicalGradient z) q volume ≤
      ENNReal.ofReal (level ℓ θ) * eLpNorm h p volume := by
  have hm := (gradient_continuous E.smooth).aestronglyMeasurable (μ := volume)
  have hl := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := q) (μ := volume)
    (f := fun n : ℕ => (ball (0 : Domain 3) n).indicator (classicalGradient z))
    (fun n => hm.indicator measurableSet_ball) (classicalGradient z) (.of_forall fun x => by
      obtain ⟨m,hx⟩ := exists_nat_gt ‖x‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      rw [indicator_of_mem]
      exact mem_ball_zero_iff.mpr (hx.trans_le (Nat.cast_le.mpr hn)))
  refine hl.trans ((liminf_le_liminf (.of_forall fun n => ?_)).trans_eq (liminf_const _))
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball]
  exact gradient_on E hθ he he' hp hr hs hq h₁ ht measure_ball_lt_top.ne

omit E hθ he he' hp

/-- The constant `C(ℓ)` for both rows of exponents. -/
def testBound (ℓ : ℝ) : ℝ := 26 * S₃ ^ 2 / ℓ

/-- The exponents of the two rows `p, p', r, q`. -/
theorem rows : ((12/11 : ℝ≥0∞)⁻¹ + 12⁻¹ = 1 ∧ (12/7 : ℝ≥0∞)⁻¹ + 3⁻¹ = (12/11)⁻¹ ∧
      (4 : ℝ≥0∞)⁻¹ + 2/3 = (12/11)⁻¹) ∧
    (42/41 : ℝ≥0∞)⁻¹ + 42⁻¹ = 1 ∧ (14/9 : ℝ≥0∞)⁻¹ + 3⁻¹ = (42/41)⁻¹ ∧
      (42/13 : ℝ≥0∞)⁻¹ + 2/3 = (42/41)⁻¹ := by
  have h : (2/3 : ℝ≥0∞) ≠ ⊤ := by finiteness
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩ <;>
  · rw [← ENNReal.toReal_eq_toReal_iff' (by simp [h]) (by simp),
      ENNReal.toReal_add (by simp) (by simp [h])]
    norm_num

/-- `st:fd040-2:exterior-paths`: `‖z‖_r + ‖Dz‖_q ≤ C(ℓ) ‖h‖_p` for both rows of exponents. -/
theorem exterior_paths (E : Tested ℓ L Q z h) {p r q : ℝ≥0∞}
    (hrow : (p = 12/11 ∧ r = 4 ∧ q = 12/7) ∨ (p = 42/41 ∧ r = 42/13 ∧ q = 14/9))
    (hp : MemLp h p volume) :
    eLpNorm z r volume + eLpNorm (classicalGradient z) q volume ≤
      ENNReal.ofReal (testBound ℓ) * eLpNorm h p volume := by
  have hS := S₃_pos
  have hℓ := E.pos
  have close {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) (1/2)) (hk : (1 - 2*θ)⁻¹ ≤ 13)
      {a b : ℝ≥0∞} (ha : a ≤ ENNReal.ofReal (level ℓ θ) * eLpNorm h p volume)
      (hb : b ≤ ENNReal.ofReal (level ℓ θ) * eLpNorm h p volume) :
      a + b ≤ ENNReal.ofReal (testBound ℓ) * eLpNorm h p volume := by
    have hl : 0 ≤ level ℓ θ :=
      div_nonneg (sq_nonneg _) (mul_nonneg hℓ.le (by linarith [hθ.2]))
    refine (add_le_add ha hb).trans ?_
    rw [← add_mul,← ENNReal.ofReal_add hl hl]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h₁ : level ℓ θ = S₃ ^ 2 / ℓ * (1 - 2*θ)⁻¹ := by
      rw [level,div_mul_eq_div_div,div_eq_mul_inv]
    have h₂ : level ℓ θ ≤ S₃ ^ 2 / ℓ * 13 := by
      rw [h₁]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
    have h₃ : testBound ℓ = S₃ ^ 2 / ℓ * 13 + S₃ ^ 2 / ℓ * 13 := by
      rw [testBound]
      ring
    exact h₃ ▸ add_le_add h₂ h₂
  have num {a b c : ℝ≥0∞} (h : ENNReal.toReal a * ENNReal.toReal b = c.toReal) (ha : a ≠ ⊤)
      (hb : b ≠ ⊤) (hc : c ≠ ⊤) : a * b = c := by
    rwa [← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top ha hb) hc,ENNReal.toReal_mul]
  have sum {a b c : ℝ≥0∞} (h : ENNReal.toReal a + ENNReal.toReal b = c.toReal) (ha : a ≠ ⊤)
      (hb : b ≠ ⊤) (hc : c ≠ ⊤) : a + b = c := by
    rwa [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨ha,hb⟩) hc,
      ENNReal.toReal_add ha hb]
  have ofr {a : ℝ} (ha : 0 ≤ a) : (ENNReal.ofReal a).toReal = a := ENNReal.toReal_ofReal ha
  obtain ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ := hrow
  · have hθ : (1/3:ℝ) ∈ Ioo (0:ℝ) (1/2) := ⟨by norm_num,by norm_num⟩
    have he : (12/11 : ℝ≥0∞)⁻¹ + 12⁻¹ = 1⁻¹ := by rw [inv_one]; exact rows.1.1
    have he' : (12 : ℝ≥0∞) * ENNReal.ofReal ((1 - 2*(1/3)) / (1 - 1/3)) = 6 :=
      num (by rw [ofr (by norm_num)]; norm_num) (by finiteness) (by finiteness) (by finiteness)
    have hr : (4 : ℝ≥0∞) * ENNReal.ofReal (1 - 1/3)⁻¹ = 6 :=
      num (by rw [ofr (by norm_num)]; norm_num) (by finiteness) (by finiteness) (by finiteness)
    exact close hθ (by norm_num) (value_bound E hθ he he' hp hr)
      (gradient_bound E hθ he he' hp (s := 12) hr
        (num (by rw [ofr (by norm_num)]; norm_num) (by finiteness) (by finiteness)
          (by finiteness))
        (sum (by norm_num) (by simp) (by simp) (by simp)) (by norm_num)
        (by finiteness))
  · have hθ : (6/13:ℝ) ∈ Ioo (0:ℝ) (1/2) := ⟨by norm_num,by norm_num⟩
    have he : (42/41 : ℝ≥0∞)⁻¹ + 42⁻¹ = 1⁻¹ := by rw [inv_one]; exact rows.2.1
    have he' : (42 : ℝ≥0∞) * ENNReal.ofReal ((1 - 2*(6/13)) / (1 - 6/13)) = 6 :=
      num (by rw [ofr (by norm_num)]; norm_num) (by finiteness) (by finiteness) (by finiteness)
    have hr : (42/13 : ℝ≥0∞) * ENNReal.ofReal (1 - 6/13)⁻¹ = 6 :=
      num (by rw [ofr (by norm_num)]; norm_num) (by finiteness) (by finiteness) (by finiteness)
    exact close hθ (by norm_num) (value_bound E hθ he he' hp hr)
      (gradient_bound E hθ he he' hp (s := 7) hr
        (num (by rw [ofr (by norm_num)]; norm_num) (by finiteness) (by finiteness)
          (by finiteness))
        (sum (by norm_num) (by simp) (by simp) (by simp))
        (by rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num) (by finiteness))

end Curvature.Connection.Temporal.EnergyTest
