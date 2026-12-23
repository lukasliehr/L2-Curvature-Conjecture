import Curvature.Fourier.Background.Minkowski
import Curvature.Recovery.SignedData
import Curvature.Strichartz.Parametrix.Joint

/-!
# Coarea estimate for a projected contraction

The core of Lemma `st:fm178-1:signed-coarea`. The spatial derivatives of a scalar with signed radial
data are contracted with three Borel fields. At a fixed label and angle the coarea formula
`dV = b dv dν_H` separates the profile from the normal contraction on the faces behind the birth.
Minkowski's inequality in the parameters, Cauchy--Schwarz on the sphere and the norm identity of the
radial transform give the constant `2√2π√K_b`. The faces enter only through the coarea formula.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal NNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Angular (Sphere)
open Atoms.Radial (product transform)
open Coarea (TemporalSlab)
open Strategy (Sign)

private theorem two_pow {Z ε : Type*} [MeasurableSpace Z] [TopologicalSpace ε]
    [ContinuousENorm ε] (u : Z → ε) (ρ : Measure Z) :
    eLpNorm u 2 ρ ^ 2 = ∫⁻ z, ‖u z‖ₑ ^ 2 ∂ρ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := u) (μ := ρ) (p := 2) two_ne_zero
  have he (x : ℝ≥0∞) : x ^ ((2:ℝ≥0):ℝ) = x ^ 2 := by
    rw [show ((2:ℝ≥0):ℝ) = ((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast]
  simp only [he] at h
  exact h

private theorem sq_half (x : ℝ≥0∞) : (x ^ 2) ^ (1/2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {g : BilinearField I M}
  {t : M → ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace SignedPhases

variable (Φ : SignedPhases I g t) (e : Fin 3 → ∀ p : M, TangentSpace I p)

/-- The contraction `Σ_a V^a (N_σ)_a` with the components `(N_σ)_a = ⟨N_σ,e_a⟩`. -/
def normalPart (Q : Fin 3 → M → F) (σ : Sign) (θ : Sphere) (p : M) : F :=
  ∑ i, g p (Φ.N σ p θ) (e i p) • Q i p

/-- Measures on the levels `u_σ(·,θ) = v` with the coarea formula `dm = b_σ dv dν_v`. -/
structure LevelMeasures [MeasurableSpace M] (m : Measure M) where
  face : Sign → Sphere → ℝ → Measure M
  level : ∀ σ θ v, ∀ᵐ p ∂face σ θ v, Φ.u σ (p,θ) = v
  coarea : ∀ σ θ {f : M → ℝ≥0∞}, Measurable f →
    ∫⁻ p, f p ∂m = ∫⁻ v, ∫⁻ p, f p * ENNReal.ofReal (Φ.b σ p θ) ∂face σ θ v

end SignedPhases

variable [MeasurableSpace M] {Φ : SignedPhases I g t} {m : Measure M}
  {e : Fin 3 → ∀ p : M, TangentSpace I p} {J K : Set ℝ} {U : M → ℝ} (D : SignedData Φ m e J K U)

namespace SignedData

/-- The length of the contracted radial integrand `1_{t ≥ s} i b⁻¹ (Σ_a V^a N_a) G`. -/
def contracted (Q : Fin 3 → M → F) (p : M) (z : D.labels.Γ × Sphere) : ℝ≥0∞ :=
  if D.birth z.1 ≤ t p then ‖∑ i, Φ.component (D.sign z.1) p z.2 (e i p) • Q i p‖ₑ *
    ‖D.G (z.1,(z.2,Φ.u (D.sign z.1) (p,z.2)))‖ₑ else 0

/-- For fields with values in `ℝ^N` this is the length in `ℂ^N` of the contraction of the three
radial integrands. -/
theorem contracted_eq {N : ℕ} (Q : Fin 3 → M → EuclideanSpace ℝ (Fin N)) (p : M)
    (z : D.labels.Γ × Sphere) : D.contracted Q p z =
      ‖(WithLp.toLp 2 fun n => ∑ i, (Q i p n : ℂ) *
        Φ.integrand D.sign D.birth D.G p (e i p) z : EuclideanSpace ℂ (Fin N))‖ₑ := by
  unfold contracted SignedPhases.integrand
  split_ifs with hz
  · let y : EuclideanSpace ℝ (Fin N) := ∑ i, Φ.component (D.sign z.1) p z.2 (e i p) • Q i p
    let G : ℂ := D.G (z.1,(z.2,Φ.u (D.sign z.1) (p,z.2)))
    have hy : ‖(WithLp.toLp 2 fun n => (y n : ℂ) : EuclideanSpace ℂ (Fin N))‖ = ‖y‖ := by
      rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
      exact congrArg Real.sqrt (Finset.sum_congr rfl fun n _ => by rw [Complex.norm_real])
    have he : (WithLp.toLp 2 fun n => ∑ i, (Q i p n : ℂ) * (Complex.I *
        (Φ.component (D.sign z.1) p z.2 (e i p) : ℂ) * G) : EuclideanSpace ℂ (Fin N)) =
        (Complex.I * G) • (WithLp.toLp 2 fun n => (y n : ℂ) : EuclideanSpace ℂ (Fin N)) := by
      ext n
      simp only [PiLp.smul_apply,smul_eq_mul,y,WithLp.ofLp_sum,WithLp.ofLp_smul,Finset.sum_apply,
        Pi.smul_apply,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    change ‖y‖ₑ * ‖G‖ₑ = _
    rw [he,enorm_smul,enorm_mul,← ofReal_norm Complex.I,Complex.norm_I,ENNReal.ofReal_one,one_mul,
      ← ofReal_norm (WithLp.toLp 2 fun n => (y n : ℂ) : EuclideanSpace ℂ (Fin N)),hy,ofReal_norm,
      mul_comm]
  · simp only [mul_zero,Finset.sum_const_zero]
    exact (enorm_zero (E := EuclideanSpace ℂ (Fin N))).symm

/-- Behind the birth the length is `b⁻¹ |Σ_a V^a N_a| |G|`. -/
theorem contracted_normal (Q : Fin 3 → M → F) {p : M} {z : D.labels.Γ × Sphere}
    (hz : D.birth z.1 ≤ t p) : D.contracted Q p z =
      ENNReal.ofReal (Φ.b (D.sign z.1) p z.2)⁻¹ *
        ‖Φ.normalPart e Q (D.sign z.1) z.2 p‖ₑ *
          ‖D.G (z.1,(z.2,Φ.u (D.sign z.1) (p,z.2)))‖ₑ := by
  have hb := inv_nonneg.mpr (Φ.b_pos (D.sign z.1) p z.2).le
  rw [contracted,if_pos hz,← Real.enorm_of_nonneg hb,SignedPhases.normalPart]
  refine congrArg (· * _) ?_
  rw [← enorm_smul,Finset.smul_sum]
  simp only [SignedPhases.component,smul_smul]

theorem measurable_line :
    Measurable fun z : D.labels.Γ × Sphere => ∫⁻ v, ‖D.G (z.1,(z.2,v))‖ₑ ^ 2 := by
  refine Measurable.lintegral_prod_right'
    (f := fun w : (D.labels.Γ × Sphere) × ℝ => ‖D.G (w.1.1,(w.1.2,w.2))‖ₑ ^ 2) ?_
  exact (D.measurable_G.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).enorm.pow_const 2

/-- The angular and label integral of the line norms of the radial transforms. -/
theorem line_mass : ∫⁻ z, (∫⁻ v, ‖D.G (z.1,(z.2,v))‖ₑ ^ 2) ^ (1/2 : ℝ)
    ∂D.labels.ν.prod Angular.σ ≤
      ENNReal.ofReal (2 * √2 * Real.pi) * ENNReal.ofReal D.budget := by
  have hm := D.measurable_line
  rw [lintegral_prod _ (hm.pow_const _).aemeasurable,D.budget_enorm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (D.represents.mono fun γ hγ => ?_)
  have hs : Measurable fun θ : Sphere => ∫⁻ v, ‖D.G (γ,(θ,v))‖ₑ ^ 2 :=
    hm.comp measurable_prodMk_left
  have h₁ := ENNReal.lintegral_mul_le_Lp_mul_Lq Angular.σ Real.HolderConjugate.two_two
    (hs.pow_const (1/2 : ℝ)).aemeasurable (aemeasurable_const (b := (1:ℝ≥0∞)))
  have h₂ : ∫⁻ θ, (∫⁻ v, ‖D.G (γ,(θ,v))‖ₑ ^ 2) ∂Angular.σ = ‖transform (D.f γ)‖ₑ ^ 2 := by
    have hG : Measurable fun z : Sphere × ℝ => ‖D.G (γ,z)‖ₑ ^ 2 :=
      (D.measurable_G.comp measurable_prodMk_left).enorm.pow_const 2
    rw [Lp.enorm_def,← eLpNorm_congr_ae hγ,two_pow]
    exact (lintegral_prod _ hG.aemeasurable).symm
  have h₃ : √(2 * Real.pi) * √(4 * Real.pi) = 2 * √2 * Real.pi := by
    have hp := Real.pi_pos
    rw [← Real.sqrt_mul (by positivity),
      show 2 * Real.pi * (4 * Real.pi) = 2 * (2 * Real.pi) ^ 2 by ring,
      Real.sqrt_mul (by norm_num),Real.sqrt_sq (by positivity)]
    ring
  have h₄ : ‖transform (D.f γ)‖ₑ = ENNReal.ofReal √(2 * Real.pi) * ‖D.f γ‖ₑ := by
    rw [← ofReal_norm,Atoms.Radial.norm_transform,ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ofReal_norm]
  have h₅ (x : ℝ≥0∞) : (x ^ (1/2 : ℝ)) ^ (2 : ℝ) = x := by
    rw [← ENNReal.rpow_mul]
    norm_num
  simp only [Pi.mul_apply,mul_one,h₅,ENNReal.one_rpow,lintegral_one] at h₁
  rw [h₂,sq_half,Angular.sphere_mass_ennreal,h₄,ENNReal.ofReal_rpow_of_nonneg
    (by have := Real.pi_pos; positivity) (by norm_num),← Real.sqrt_eq_rpow] at h₁
  refine h₁.trans (le_of_eq ?_)
  rw [mul_right_comm,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),h₃]

variable {Ω : Set M} {Q : Fin 3 → M → F} {L : ℝ≥0∞} {k : ℝ}

/-- The coarea formula for one label and one angle. -/
theorem section_square (Λ : Φ.LevelMeasures m) (hΩ : MeasurableSet Ω) (ht : Measurable t)
    (z : D.labels.Γ × Sphere) (hQ : Measurable fun p => D.contracted Q p z)
    (hL : ∀ v, eLpNorm (Φ.normalPart e Q (D.sign z.1) z.2) 2
      ((Λ.face (D.sign z.1) z.2 v).restrict (Ω ∩ {p | D.birth z.1 ≤ t p})) ≤ L)
    (hb : ∀ p ∈ Ω, (Φ.b (D.sign z.1) p z.2)⁻¹ ≤ k) :
    ∫⁻ p in Ω, D.contracted Q p z ^ 2 ∂m ≤
      ENNReal.ofReal k * L ^ 2 * ∫⁻ v, ‖D.G (z.1,(z.2,v))‖ₑ ^ 2 := by
  let S : Set M := Ω ∩ {p | D.birth z.1 ≤ t p}
  have hS : MeasurableSet S := hΩ.inter (measurableSet_le measurable_const ht)
  have hG : Measurable fun v : ℝ => ‖D.G (z.1,(z.2,v))‖ₑ ^ 2 :=
    (D.measurable_G.comp (measurable_prodMk_left.comp measurable_prodMk_left)).enorm.pow_const 2
  rw [← lintegral_indicator hΩ,Λ.coarea (D.sign z.1) z.2 ((hQ.pow_const 2).indicator hΩ),
    ← lintegral_const_mul _ hG]
  refine lintegral_mono fun v => ?_
  let c : ℝ≥0∞ := ENNReal.ofReal k * ‖D.G (z.1,(z.2,v))‖ₑ ^ 2
  have hc : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top enorm_ne_top)
  have key : ∀ᵐ p ∂Λ.face (D.sign z.1) z.2 v,
      Ω.indicator (fun p => D.contracted Q p z ^ 2) p *
        ENNReal.ofReal (Φ.b (D.sign z.1) p z.2) ≤
      c * S.indicator (fun p => ‖Φ.normalPart e Q (D.sign z.1) z.2 p‖ₑ ^ 2) p := by
    filter_upwards [Λ.level (D.sign z.1) z.2 v] with p hp
    by_cases hpΩ : p ∈ Ω
    · by_cases hz : D.birth z.1 ≤ t p
      · have hb₀ := Φ.b_pos (D.sign z.1) p z.2
        have h₁ : ENNReal.ofReal (Φ.b (D.sign z.1) p z.2)⁻¹ *
            ENNReal.ofReal (Φ.b (D.sign z.1) p z.2) = 1 := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hb₀.le),inv_mul_cancel₀ hb₀.ne',
            ENNReal.ofReal_one]
        rw [indicator_of_mem hpΩ,indicator_of_mem (show p ∈ S from ⟨hpΩ,hz⟩),
          D.contracted_normal Q hz,hp]
        set β := ENNReal.ofReal (Φ.b (D.sign z.1) p z.2)⁻¹
        set β' := ENNReal.ofReal (Φ.b (D.sign z.1) p z.2)
        set x := ‖Φ.normalPart e Q (D.sign z.1) z.2 p‖ₑ
        set y := ‖D.G (z.1,(z.2,v))‖ₑ
        calc (β * x * y) ^ 2 * β' = (β * β') * (β * y ^ 2 * x ^ 2) := by ring
          _ = β * y ^ 2 * x ^ 2 := by rw [h₁,one_mul]
          _ ≤ c * x ^ 2 := by
            refine mul_le_mul_left (mul_le_mul_left ?_ _) _
            exact ENNReal.ofReal_le_ofReal (hb p hpΩ)
      · rw [indicator_of_mem hpΩ,contracted,if_neg hz]
        simp
    · rw [indicator_of_notMem hpΩ,zero_mul]
      exact zero_le
  refine (lintegral_mono_ae key).trans ?_
  rw [lintegral_const_mul' _ _ hc,lintegral_indicator hS,← two_pow]
  calc c * _ ≤ c * L ^ 2 := mul_le_mul_right (pow_le_pow_left' (hL v) 2) _
    _ = _ := by simp only [c]; ring

/-- The integral of the absolute contracted radial integrand. Only the coarea formula for the
levels is used. -/
theorem contracted_norm [SigmaFinite m] (Λ : Φ.LevelMeasures m) (hΩ : MeasurableSet Ω)
    (ht : Measurable t)
    (hQ : Measurable fun w : M × (D.labels.Γ × Sphere) => D.contracted Q w.1 w.2)
    (hL : ∀ γ θ v, eLpNorm (Φ.normalPart e Q (D.sign γ) θ) 2
      ((Λ.face (D.sign γ) θ v).restrict (Ω ∩ {p | D.birth γ ≤ t p})) ≤ L)
    (hb : ∀ σ θ, ∀ p ∈ Ω, (Φ.b σ p θ)⁻¹ ≤ k) :
    eLpNorm (fun p => ∫⁻ z, D.contracted Q p z ∂D.labels.ν.prod Angular.σ) 2 (m.restrict Ω) ≤
      ENNReal.ofReal (2 * √2 * Real.pi * √k) * L * ENNReal.ofReal D.budget := by
  have h₁ := Fourier.lintegral_minkowski (μ := m.restrict Ω) (ν := D.labels.ν.prod Angular.σ)
    (p := 2) one_le_two hQ.aemeasurable
  have h₂ : eLpNorm (fun p => ∫⁻ z, D.contracted Q p z ∂D.labels.ν.prod Angular.σ) 2
      (m.restrict Ω) = (∫⁻ p in Ω, (∫⁻ z, D.contracted Q p z
        ∂D.labels.ν.prod Angular.σ) ^ (2:ℝ) ∂m) ^ (1 / (2:ℝ)) := by
    rw [← sq_half (eLpNorm _ 2 _),two_pow]
    refine congrArg (· ^ (1/2 : ℝ)) (lintegral_congr fun p => ?_)
    rw [enorm_eq_self,← ENNReal.rpow_natCast]
    norm_num
  rw [h₂]
  refine h₁.trans ?_
  have h₃ (z : D.labels.Γ × Sphere) :
      (∫⁻ p in Ω, D.contracted Q p z ^ (2:ℝ) ∂m) ^ (1 / (2:ℝ)) ≤
        ENNReal.ofReal √k * L * (∫⁻ v, ‖D.G (z.1,(z.2,v))‖ₑ ^ 2) ^ (1/2 : ℝ) := by
    have h := D.section_square Λ hΩ ht z (hQ.comp measurable_prodMk_right) (hL z.1 z.2)
      (hb (D.sign z.1) z.2)
    have he : ∫⁻ p in Ω, D.contracted Q p z ^ (2:ℝ) ∂m =
        ∫⁻ p in Ω, D.contracted Q p z ^ 2 ∂m := lintegral_congr fun p => by
      rw [← ENNReal.rpow_natCast]
      norm_num
    rw [he]
    refine (ENNReal.rpow_le_rpow h (by norm_num)).trans (le_of_eq ?_)
    have hk : ENNReal.ofReal k ^ (1/2 : ℝ) = ENNReal.ofReal √k := by
      rcases le_total 0 k with h₀ | h₀
      · rw [ENNReal.ofReal_rpow_of_nonneg h₀ (by norm_num),← Real.sqrt_eq_rpow]
      · rw [Real.sqrt_eq_zero_of_nonpos h₀,ENNReal.ofReal_of_nonpos h₀,ENNReal.ofReal_zero]
        exact ENNReal.zero_rpow_of_pos (by norm_num)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      hk,sq_half]
  refine (lintegral_mono h₃).trans ?_
  rw [lintegral_const_mul _ (D.measurable_line.pow_const _)]
  refine (mul_le_mul_right D.line_mass _).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (p := 2 * √2 * Real.pi) (by have := Real.pi_pos; positivity)]
  ring

/-- Almost everywhere over the cut the contracted derivatives are bounded by the integral of the
absolute contracted integrand. -/
theorem contraction_le [CompleteSpace F] (Q : Fin 3 → M → F) : ∀ᵐ p ∂m.restrict (t ⁻¹' K),
    ‖∑ i, mvfderiv I U p (e i p) • Q i p‖ₑ ≤
      ∫⁻ z, D.contracted Q p z ∂D.labels.ν.prod Angular.σ := by
  refine D.identity.mono fun p hp => ?_
  let r (i : Fin 3) (z : D.labels.Γ × Sphere) : ℝ :=
    (Φ.integrand D.sign D.birth D.G p (e i p) z).re
  have h₁ (i : Fin 3) : mvfderiv I U p (e i p) = ∫ z, r i z ∂D.labels.ν.prod Angular.σ := by
    have h := congrArg Complex.re (hp i).2
    rw [Complex.ofReal_re] at h
    exact h.trans (integral_re (hp i).1).symm
  have h₂ : ∑ i, mvfderiv I U p (e i p) • Q i p =
      ∫ z, ∑ i, r i z • Q i p ∂D.labels.ν.prod Angular.σ := by
    have hi (i : Fin 3) : Integrable (fun z => r i z • Q i p) (D.labels.ν.prod Angular.σ) :=
      (hp i).1.re.smul_const _
    rw [integral_finsetSum _ fun i _ => hi i]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_smul_const,h₁]
  rw [h₂]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z => ?_)
  by_cases hz : D.birth z.1 ≤ t p
  · let G : ℂ := D.G (z.1,(z.2,Φ.u (D.sign z.1) (p,z.2)))
    have h₃ (i : Fin 3) : r i z =
        (Complex.I * G).re * Φ.component (D.sign z.1) p z.2 (e i p) := by
      simp only [r,SignedPhases.integrand,if_pos hz]
      rw [mul_right_comm,mul_comm,Complex.re_ofReal_mul,mul_comm]
    simp only [h₃,mul_smul,← Finset.smul_sum]
    rw [contracted,if_pos hz,enorm_smul,mul_comm]
    refine mul_le_mul_right ?_ _
    rw [← ofReal_norm,← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((Complex.abs_re_le_norm _).trans (le_of_eq ?_))
    rw [norm_mul,Complex.norm_I,one_mul]
  · have h₃ (i : Fin 3) : r i z = 0 := by
      simp only [r,SignedPhases.integrand,if_neg hz,Complex.zero_re]
    simp [h₃]

/-- The length of the contracted integrand is a Borel function of the point, the label and the
angle. -/
theorem measurable_contracted [BorelSpace M] [SecondCountableTopology M] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F] (ht : Measurable t)
    (hc : ∀ σ i, Continuous fun w : M × Sphere => Φ.component σ w.1 w.2 (e i w.1))
    (hQ : ∀ i, Measurable (Q i)) :
    Measurable fun w : M × (D.labels.Γ × Sphere) => D.contracted Q w.1 w.2 := by
  haveI : Finite Sign := (Set.toFinite ({-1,1} : Set ℝ)).to_subtype
  have hσ : Measurable fun w : M × (D.labels.Γ × Sphere) => D.sign w.2.1 :=
    D.measurable_sign.comp (measurable_fst.comp measurable_snd)
  have hθ : Measurable fun w : M × (D.labels.Γ × Sphere) => (w.1,w.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have h₁ (i : Fin 3) : Measurable fun w : M × (D.labels.Γ × Sphere) =>
      Φ.component (D.sign w.2.1) w.1 w.2.2 (e i w.1) :=
    (measurable_from_prod_countable_right (f := fun y : Sign × (M × Sphere) =>
      Φ.component y.1 y.2.1 y.2.2 (e i y.2.1)) fun σ => (hc σ i).measurable).comp (hσ.prodMk hθ)
  have h₂ : Measurable fun w : M × (D.labels.Γ × Sphere) =>
      Φ.u (D.sign w.2.1) (w.1,w.2.2) :=
    (measurable_from_prod_countable_right (f := fun y : Sign × (M × Sphere) => Φ.u y.1 y.2)
      fun σ => (Coarea.scalar_contMDiff (Φ.smooth σ)).continuous.measurable).comp (hσ.prodMk hθ)
  have h₃ : Measurable fun w : M × (D.labels.Γ × Sphere) =>
      ‖∑ i, Φ.component (D.sign w.2.1) w.1 w.2.2 (e i w.1) • Q i w.1‖ₑ :=
    (Finset.measurable_fun_sum _ fun i _ => (h₁ i).smul ((hQ i).comp measurable_fst)).enorm
  have h₄ : Measurable fun w : M × (D.labels.Γ × Sphere) =>
      ‖D.G (w.2.1,(w.2.2,Φ.u (D.sign w.2.1) (w.1,w.2.2)))‖ₑ :=
    (D.measurable_G.comp ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk h₂))).enorm
  exact Measurable.ite (measurableSet_le (D.measurable_birth.comp
    (measurable_fst.comp measurable_snd)) (ht.comp measurable_fst)) (h₃.mul h₄) measurable_const

/-- Lemma `st:fm178-1:signed-coarea` for measures on the levels with the coarea formula. The fields
are Borel on `Ω`, and their values outside `Ω` do not enter. -/
theorem coarea_bound [BorelSpace M] [SecondCountableTopology M] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [SigmaFinite m]
    (Λ : Φ.LevelMeasures m) (ht : Measurable t)
    (hc : ∀ σ i, Continuous fun w : M × Sphere => Φ.component σ w.1 w.2 (e i w.1))
    (hΩ : MeasurableSet Ω) (hK : Ω ⊆ t ⁻¹' K) (hQ : ∀ i, Measurable (Ω.restrict (Q i)))
    (hL : ∀ γ θ v, eLpNorm (Φ.normalPart e Q (D.sign γ) θ) 2
      ((Λ.face (D.sign γ) θ v).restrict (Ω ∩ {p | D.birth γ ≤ t p})) ≤ L)
    (hb : ∀ σ θ, ∀ p ∈ Ω, (Φ.b σ p θ)⁻¹ ≤ k) :
    eLpNorm (fun p => ∑ i, mvfderiv I U p (e i p) • Q i p) 2 (m.restrict Ω) ≤
        ENNReal.ofReal (2 * √2 * Real.pi * √k) * L * ENNReal.ofReal D.budget ∧
      eLpNorm (fun p => ∫⁻ z, D.contracted Q p z ∂D.labels.ν.prod Angular.σ) 2 (m.restrict Ω) ≤
        ENNReal.ofReal (2 * √2 * Real.pi * √k) * L * ENNReal.ofReal D.budget := by
  let R (i : Fin 3) : M → F := Ω.indicator (Q i)
  have hR (i : Fin 3) {p : M} (hp : p ∈ Ω) : R i p = Q i p := indicator_of_mem hp _
  have hm (i : Fin 3) : Measurable (R i) := by
    refine measurable_of_restrict_of_restrict_compl hΩ ?_ ?_
    · have he : Ω.restrict (R i) = Ω.restrict (Q i) := funext fun x => hR i x.property
      rw [he]
      exact hQ i
    · have he : Ωᶜ.restrict (R i) = fun _ => 0 :=
        funext fun x => indicator_of_notMem x.property _
      rw [he]
      exact measurable_const
  have hC : eLpNorm (fun p => ∫⁻ z, D.contracted Q p z ∂D.labels.ν.prod Angular.σ) 2
      (m.restrict Ω) ≤ ENNReal.ofReal (2 * √2 * Real.pi * √k) * L * ENNReal.ofReal D.budget := by
    have h := D.contracted_norm (Q := R) (L := L) Λ hΩ ht (D.measurable_contracted ht hc hm)
      (fun γ θ v => by
        refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (hL γ θ v)
        filter_upwards [ae_restrict_mem (hΩ.inter (measurableSet_le measurable_const ht))] with p hp
        exact Finset.sum_congr rfl fun i _ => by rw [hR i hp.1]) hb
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) h
    filter_upwards [ae_restrict_mem hΩ] with p hp
    exact lintegral_congr fun z => by simp only [contracted,hR _ hp]
  refine ⟨le_trans (eLpNorm_mono_enorm_ae ?_) hC,hC⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hK (D.contraction_le Q)] with p hp
  rwa [enorm_eq_self]

end SignedData

end Curvature.Recovery
