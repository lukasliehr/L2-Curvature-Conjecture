import Curvature.Aggregation.SpectralSum.AngularPairing
import Curvature.Aggregation.SpectralSum.SmoothedPairing

/-!
# The three pairings for one component

For Lemma `st:fd147-1:localized-pairing`. For one of the four scalar multipliers let `Y_j` be the
output on the shell `I_j` and `G = ∑_jY_j`. The pairing of `G` with itself is the sum of the
pairings of `Y_j` with `G - G_j`, of `i div J_j` with `G_j` and of `-iA_w(λ⁻¹h_j)` with `G_j`, where
`G_j` are the averages of `G` at the length `2^{-j}`. The first sum is bounded by the scalar
smoothing lemma, the second by integration by parts and Cauchy--Schwarz in `j`, the third by the
level estimate at almost every fixed angle. Each of them costs `C e_p‖h‖‖G‖`, and division by `‖G‖`
gives the bound of one component.
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open ScalarSmoothing (SpaceBounded len len_pos)
open Spectral hiding annulus
open SpectralSum
open Strichartz (inversePower)

namespace SpectralSum

/-- Division by a finite norm. -/
theorem square_absorb {M a : ℝ≥0∞} (hM : M ≠ ⊤) (h : M ^ 2 ≤ a * M) : M ≤ a := by
  by_cases h0 : M = 0
  · rw [h0]
    exact zero_le
  · rw [sq] at h
    exact (ENNReal.mul_le_mul_iff_left h0 hM).mp h

/-- The squared norm as a pairing. -/
theorem pair_self {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f : Y → ℂ} (hf : MemLp f 2 μ) :
    ‖∫ y, f y * conj (f y) ∂μ‖ₑ = eLpNorm f 2 μ ^ 2 := by
  rw [(pair_inner hf hf).2,inner_self_eq_norm_sq_to_K,← ofReal_norm,norm_pow]
  simp only [RCLike.norm_ofReal,abs_norm]
  rw [ENNReal.ofReal_pow (norm_nonneg _),Lp.norm_toLp,ENNReal.ofReal_toReal hf.2.ne]

/-- `(∑_j(a‖h_j‖)²)^{1/2} = a‖h‖`. -/
theorem shellPart_scaled {A : ℝ} {n : ℕ} {h : Space → ℂ} (hn : A < 2^(n+1))
    (d : Datum (band 1 A) h) (a : ℝ≥0∞) : (∑ j ∈ Finset.range (n+1),
      (a * eLpNorm (shellPart h j) 2 volume) ^ 2) ^ (1/2 : ℝ) = a * eLpNorm h 2 volume := by
  simp only [mul_pow]
  rw [← Finset.mul_sum,shellPart_norm hn d,← mul_pow,root_square]

end SpectralSum

variable {c : Extension.Classical.Choices} {B : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters B}

namespace PhysicalData

variable {C : PhysicalChoices p} {S η : ℝ} (D : PhysicalData C S η)

/-- The three sums for one component. The hypotheses are the conclusions of the shell lemma with the
constant `C_t` and the estimate at every fixed angle with the constant `K₁`. -/
theorem component_bound {Ct : ℝ} (hCt : 1 ≤ Ct) (o : Option (Fin 3)) (m : ℕ)
    (hs : ∀ (j : ℕ) (h : Space → ℂ), MemLp h 2 volume → (∀ᵐ ξ, ξ ∉ octave j → h ξ = 0) →
      let Y := D.out (D.shellSymbol o m) h
      let J := D.vectorOut (D.lapseSymbol o m) (inversePower 1 h)
      (SpaceC1 S Y ∧ ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → 2 * C.R < ‖x.2‖ → Y x = 0) ∧
      eLpNorm (fun x => vecLength D.datum.slab x (D.vectorOut (D.lapseSymbol o m) h x)) 2
          D.dV₀ + ENNReal.ofReal ((2^j)⁻¹) *
            eLpNorm (cartSlope fun x => (D.rho x : ℂ) * Y x) 2 (slabMeasure S) ≤
        ENNReal.ofReal (Ct * D.e m) * eLpNorm h 2 volume ∧
      ((∀ i, SpaceC1 S fun x => J x i) ∧
        ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → 2 * C.R < ‖x.2‖ → J x = 0) ∧
      ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → complexDiv D.datum.slab J x =
        D.out (D.shellDiv o m) (inversePower 1 h) x - Complex.I * Y x)
    {n : ℕ} {A : ℝ} (hn : A < 2^(n+1)) {g : Space → ℂ} (d : Datum (band 1 A) g) {K₁ : ℝ}
    (hK₁ : 0 ≤ K₁)
    (hL : ∀ (G : ℕ → ℝ × Space → ℂ), (∀ j ∈ Finset.range (n+1),
        SpaceC1 S (G j) ∧ SpaceBounded S (G j)) → ∀ (θ : Sphere) (q : ℕ → ℝ → ℂ),
      (∀ j ∈ Finset.range (n+1),
        MemLp (q j) 2 (volume.restrict (Ico ((2:ℝ)^j) (2^(j+1))))) →
      ‖∑ j ∈ Finset.range (n+1), ∫ x, (∫ l in Ico ((2:ℝ)^j) (2^(j+1)),
        Complex.exp (Complex.I * ↑(l * D.phase.u (x.1,x.2,θ))) * q j l) *
          (D.shellDiv o m x θ : ℂ) * conj (G j x) ∂D.dV₀‖ₑ ≤
        ENNReal.ofReal K₁ * (∑ j ∈ Finset.range (n+1),
          ∫⁻ l in Ico ((2:ℝ)^j) (2^(j+1)), ‖q j l‖ₑ ^ 2) ^ (1/2 : ℝ) *
          (eLpNorm (fun x => ⨆ j ∈ Finset.range (n+1), ‖G j x‖ₑ) 2 (slabMeasure S) ^ 2 +
            ∑ j ∈ Finset.range (n+1), ENNReal.ofReal (len j ^ 2) *
              eLpNorm (cartSlope (G j)) 2 (slabMeasure S) ^ 2) ^ (1/2 : ℝ))
    (hw : SmoothAmp S (D.shellDiv o m)) (hfin : eLpNorm (D.out (D.shellSymbol o m) g) 2 D.dV₀ < ⊤) :
    eLpNorm (D.out (D.shellSymbol o m) g) 2 D.dV₀ ≤
      ENNReal.ofReal ((testConstant * (Ct * D.e m) + Ct * D.e m * (9 * C.K * C.K * √testConstant) +
        K₁ * √(4 * Real.pi) * √testConstant) * C.K) * eLpNorm g 2 volume := by
  have hK : 0 ≤ C.K := zero_le_one.trans C.one_le_K
  have hS := D.datum.pos
  have hS1 := D.datum.le_one
  have hf0 := testConstant_nonneg
  have hr0 := Real.sqrt_nonneg testConstant
  have hr1 := Real.sqrt_nonneg (4 * Real.pi)
  have hCe : 0 ≤ Ct * D.e m := mul_nonneg (zero_le_one.trans hCt) (D.e_pos m).le
  let Y : ℕ → ℝ × Space → ℂ := fun j => D.out (D.shellSymbol o m) (shellPart g j)
  let J : ℕ → ℝ × Space → CSpace := fun j =>
    D.vectorOut (D.lapseSymbol o m) (inversePower 1 (shellPart g j))
  let W : ℕ → ℝ × Space → ℂ := fun j => D.out (D.shellDiv o m) (inversePower 1 (shellPart g j))
  let G : ℝ × Space → ℂ := D.out (D.shellSymbol o m) g
  have dj (j : ℕ) := shellPart_datum d j
  have hsj (j : ℕ) := hs j (shellPart g j) (dj j).square (.of_forall (dj j).off)
  have hq := D.shellSymbol_smooth o m
  have hG : SpaceC1 S G := (D.out_regular one_pos hq d).1
  have hG0 : SpaceBounded S G := ⟨2 * C.R,fun x _ hx =>
    D.out_off (fun θ => D.shellSymbol_off o m hx.le θ) g⟩
  have hY (j : ℕ) : SpaceC1 S (Y j) ∧ SpaceBounded S (Y j) := ⟨(hsj j).1.1,2 * C.R,(hsj j).1.2⟩
  have hT (j : ℕ) := smoothed_regular hG hG0 j
  have hδ (j : ℕ) : (0:ℝ) < 2^j := pow_pos two_pos j
  have hWr (j : ℕ) : SpaceC1 S (W j) :=
    (D.out_regular (hδ j) hw ((octave_shift (dj j)).1.1.mono (octave_band j))).1
  have hdiv (j : ℕ) (x : ℝ × Space) (hx : x.1 ∈ Icc 0 S) :
      complexDiv D.datum.slab (J j) x = W j x - Complex.I * Y j x := (hsj j).2.2.2 x hx
  set N := eLpNorm g 2 volume with hN
  set M := eLpNorm G 2 D.dV₀ with hM
  set M' := eLpNorm G 2 (slabMeasure S) with hM'
  have hMM : M' ≤ ENNReal.ofReal C.K * M := by
    have h1 := D.slab_norm_le fun x => ‖G x‖
    rwa [eLpNorm_norm,eLpNorm_norm] at h1
  -- the first sum
  have t1 : ∑ j ∈ Finset.range (n+1), ‖∫ x, Y j x * conj (G x - smoothed G j x) ∂D.dV₀‖ₑ ≤
      ENNReal.ofReal (testConstant * (Ct * D.e m)) * (N * M') := by
    refine (D.difference_pairing hY hG hG0 n).trans ?_
    have h1 : (∑ j ∈ Finset.range (n+1), (ENNReal.ofReal (len j) *
        eLpNorm (cartSlope fun x => (D.rho x : ℂ) * Y j x) 2 (slabMeasure S)) ^ 2) ^ (1/2 : ℝ) ≤
          ENNReal.ofReal (Ct * D.e m) * N := by
      rw [hN,← shellPart_scaled hn d]
      refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
      exact pow_le_pow_left' ((self_le_add_left _ _).trans (hsj j).2.1) 2
    refine (mul_le_mul' (mul_le_mul' le_rfl h1) le_rfl).trans_eq ?_
    rw [ENNReal.ofReal_mul hf0]
    ring
  -- the second sum
  have t2 : ∑ j ∈ Finset.range (n+1),
      ‖∫ x, complexDiv D.datum.slab (J j) x * conj (smoothed G j x) ∂D.dV₀‖ₑ ≤
        ENNReal.ofReal (Ct * D.e m * (9 * C.K * C.K * √testConstant)) * (N * M') := by
    have h1 (j : ℕ) : ‖∫ x, complexDiv D.datum.slab (J j) x * conj (smoothed G j x) ∂D.dV₀‖ₑ ≤
        (ENNReal.ofReal (Ct * D.e m) * eLpNorm (shellPart g j) 2 volume) *
          (ENNReal.ofReal (9 * C.K * C.K) * (ENNReal.ofReal (len j) *
            eLpNorm (cartSlope (smoothed G j)) 2 (slabMeasure S))) := by
      have ds := (octave_shift (dj j)).1
      have h2 := (self_le_add_right _ _).trans
        (hs j (inversePower 1 (shellPart g j)) ds.1.square (.of_forall ds.1.off)).2.1
      refine (D.divergence_pairing D.frame (D.lapse_smooth.mul hq) (hδ j)
        (ds.1.mono (octave_band j)) (hT j).1 (hT j).2).trans ?_
      refine (mul_le_mul' (h2.trans (mul_le_mul' le_rfl ds.2))
        (mul_le_mul' le_rfl (D.flat_le_slab_norm _))).trans_eq ?_
      rw [ENNReal.ofReal_mul (p := 9 * C.K) (by positivity)]
      change _ * (ENNReal.ofReal (len j) * _) * _ = _
      ring
    refine (Finset.sum_le_sum fun j _ => h1 j).trans ((sum_cauchy _ _ _).trans ?_)
    rw [shellPart_scaled hn d]
    have h3 : (∑ j ∈ Finset.range (n+1), (ENNReal.ofReal (9 * C.K * C.K) * (ENNReal.ofReal (len j) *
        eLpNorm (cartSlope (smoothed G j)) 2 (slabMeasure S))) ^ 2) ^ (1/2 : ℝ) ≤
          ENNReal.ofReal (9 * C.K * C.K) * (ENNReal.ofReal (√testConstant) * M') := by
      simp only [mul_pow (ENNReal.ofReal (9 * C.K * C.K))]
      rw [← Finset.mul_sum,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),root_square]
      exact mul_le_mul' le_rfl (smoothed_slopes hS hS1 hG hG0 n)
    refine (mul_le_mul' le_rfl h3).trans_eq ?_
    rw [ENNReal.ofReal_mul hCe,ENNReal.ofReal_mul (p := 9 * C.K * C.K) (by positivity)]
    ring
  -- the third sum
  have t3 : ‖∑ j ∈ Finset.range (n+1), ∫ x, W j x * conj (smoothed G j x) ∂D.dV₀‖ₑ ≤
      ENNReal.ofReal (K₁ * √(4 * Real.pi) * √testConstant) * (N * M') := by
    refine (D.angular_pairing hw hn d (fun j _ => ⟨(hT j).1.continuousOn,(hT j).2⟩)
      (hL (smoothed G) fun j _ => hT j)).trans ?_
    refine (mul_le_mul' le_rfl (smoothed_size hS hS1 hG hG0 n)).trans_eq ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hK₁ hr1),ENNReal.ofReal_mul hK₁]
    ring
  -- the decomposition of the pairing
  have hcG : ContinuousOn (fun x => conj (G x)) (closedSlab S) :=
    Complex.continuous_conj.comp_continuousOn hG.continuousOn
  have hcT (j : ℕ) : ContinuousOn (fun x => conj (smoothed G j x)) (closedSlab S) :=
    Complex.continuous_conj.comp_continuousOn (hT j).1.continuousOn
  have hoff {f u : ℝ × Space → ℂ} (h : SpaceBounded S u) :
      SpaceBounded S fun x => f x * conj (u x) :=
    ⟨h.choose,fun x hx hR => (congrArg (fun t => f x * conj t) (h.choose_spec x hx hR)).trans
      (by rw [map_zero,mul_zero])⟩
  have i1 (j : ℕ) : Integrable (fun x => Y j x * conj (G x)) D.dV₀ :=
    D.flat_integrable ((hY j).1.continuousOn.mul hcG) (hoff hG0)
  have i2 (j : ℕ) : Integrable (fun x => Y j x * conj (smoothed G j x)) D.dV₀ :=
    D.flat_integrable ((hY j).1.continuousOn.mul (hcT j)) (hoff (hT j).2)
  have i3 (j : ℕ) : Integrable (fun x => W j x * conj (smoothed G j x)) D.dV₀ :=
    D.flat_integrable ((hWr j).continuousOn.mul (hcT j)) (hoff (hT j).2)
  have e1 : ∫ x, G x * conj (G x) ∂D.dV₀ = ∑ j ∈ Finset.range (n+1),
      ∫ x, Y j x * conj (G x) ∂D.dV₀ := by
    rw [← integral_finsetSum _ fun j _ => i1 j]
    refine integral_congr_ae (D.flat_mem.mono fun x hx => ?_)
    change G x * conj (G x) = ∑ j ∈ Finset.range (n+1), Y j x * conj (G x)
    rw [← Finset.sum_mul]
    exact congrArg (· * conj (G x)) (D.out_shells hq hn d hx)
  have e2 (j : ℕ) : ∫ x, Y j x * conj (G x) ∂D.dV₀ =
      ∫ x, Y j x * conj (G x - smoothed G j x) ∂D.dV₀ +
        (Complex.I * ∫ x, complexDiv D.datum.slab (J j) x * conj (smoothed G j x) ∂D.dV₀ -
          Complex.I * ∫ x, W j x * conj (smoothed G j x) ∂D.dV₀) := by
    have h1 : ∫ x, complexDiv D.datum.slab (J j) x * conj (smoothed G j x) ∂D.dV₀ =
        ∫ x, W j x * conj (smoothed G j x) ∂D.dV₀ -
          Complex.I * ∫ x, Y j x * conj (smoothed G j x) ∂D.dV₀ := by
      rw [← integral_const_mul,← integral_sub (i3 j) ((i2 j).const_mul _)]
      refine integral_congr_ae (D.flat_mem.mono fun x hx => ?_)
      change complexDiv D.datum.slab (J j) x * conj (smoothed G j x) = W j x *
        conj (smoothed G j x) - Complex.I * (Y j x * conj (smoothed G j x))
      rw [hdiv j x hx]
      ring
    have h2 : ∫ x, Y j x * conj (G x - smoothed G j x) ∂D.dV₀ =
        ∫ x, Y j x * conj (G x) ∂D.dV₀ - ∫ x, Y j x * conj (smoothed G j x) ∂D.dV₀ := by
      rw [← integral_sub (i1 j) (i2 j)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [map_sub,mul_sub]
    rw [h1,h2,mul_sub,← mul_assoc,Complex.I_mul_I]
    ring
  have e3 : ∫ x, G x * conj (G x) ∂D.dV₀ =
      ∑ j ∈ Finset.range (n+1), ∫ x, Y j x * conj (G x - smoothed G j x) ∂D.dV₀ +
        (Complex.I * ∑ j ∈ Finset.range (n+1),
          ∫ x, complexDiv D.datum.slab (J j) x * conj (smoothed G j x) ∂D.dV₀ -
          Complex.I * ∑ j ∈ Finset.range (n+1), ∫ x, W j x * conj (smoothed G j x) ∂D.dV₀) := by
    rw [e1,Finset.sum_congr rfl fun j _ => e2 j,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.mul_sum,Finset.mul_sum]
  have hGm : MemLp G 2 D.dV₀ := ⟨(D.slab_aesm hG.continuousOn).1,hfin⟩
  have hI (w : ℂ) : ‖Complex.I * w‖ₑ = ‖w‖ₑ := by
    rw [← ofReal_norm,← ofReal_norm,norm_mul,Complex.norm_I,one_mul]
  have key : M ^ 2 ≤ ENNReal.ofReal (testConstant * (Ct * D.e m) +
      Ct * D.e m * (9 * C.K * C.K * √testConstant) +
        K₁ * √(4 * Real.pi) * √testConstant) * (N * M') := by
    rw [hM,← pair_self hGm,e3,ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),add_mul,add_mul,add_assoc]
    refine (enorm_add_le _ _).trans (add_le_add ((enorm_sum_le _ _).trans t1)
      ((enorm_sub_le).trans (add_le_add ?_ ?_)))
    · rw [hI]
      exact (enorm_sum_le _ _).trans t2
    · rw [hI]
      exact t3
  refine square_absorb hfin.ne (key.trans ?_)
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hMM)).trans_eq ?_
  rw [ENNReal.ofReal_mul (q := C.K) (by positivity)]
  ring

end PhysicalData

end Curvature.Aggregation
