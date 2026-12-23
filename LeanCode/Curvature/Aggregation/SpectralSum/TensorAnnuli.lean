import Curvature.Aggregation.SpectralSum.ShellBounds

/-!
# One shell estimate for scalar and frame components

Lemma `st:fd147-1:tensor-annuli`. For `m = 1` and `m = g_t(N,E_k)` put `q = m a_p`,
`w = div_{g_t}(bqN)` and `ρ = √det g_t`. For `h ∈ L²(dξ)` zero almost everywhere off
`I_j = {2^j ≤ |ξ| < 2^{j+1}}` the output `Y = A_qh` is continuous with continuous spatial
derivatives up to both caps and vanishes for `|x| > 2R`. One constant `C_t ≥ 1`, chosen from the
fixed choices and `C_TP` alone, gives `‖w‖_own ≤ C_t e_p` and
`‖A_{bqN}h‖₀ + 2^{-j}‖D_x(ρY)‖_{L²(dt dx)} ≤ C_t e_p‖h‖`. The field `J = A_{bqN}(λ⁻¹h)` has the same
regularity and support, and `div_{g_t}J = A_w(λ⁻¹h) - iY`.
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Spectral hiding annulus
open SpectralSum
open Strichartz (inversePower radialPower)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

/-- A class in `L²(dξ)` which vanishes a.e. off `I_j` has a Borel representative which is zero at
every point outside `I_j`. -/
theorem SpectralSum.exists_octave_datum {j : ℕ} {h : Space → ℂ} (hh : MemLp h 2 volume)
    (h0 : ∀ᵐ ξ, ξ ∉ octave j → h ξ = 0) : ∃ g, Datum (octave j) g ∧ h =ᵐ[volume] g := by
  have h1 := hh.1.ae_eq_mk
  refine ⟨(octave j).indicator (hh.1.mk h),⟨hh.1.stronglyMeasurable_mk.measurable.indicator
    (octave_measurable j),fun ξ hξ => indicator_of_notMem hξ _,
      ((memLp_congr_ae h1).mp hh).indicator (octave_measurable j)⟩,?_⟩
  filter_upwards [h1,h0] with ξ h2 h3
  by_cases hξ : ξ ∈ octave j
  · rw [indicator_of_mem hξ,h2]
  · rw [indicator_of_notMem hξ,h3 hξ]

namespace PhysicalData

variable {C : PhysicalChoices p} {S η : ℝ} (D : PhysicalData C S η)

/-- The symbol `bq` for `q = m a_p`. -/
def lapseSymbol (o : Option (Fin 3)) (m : ℕ) (x : ℝ × Space) (θ : Sphere) : ℝ :=
  D.b x θ * D.shellSymbol o m x θ

/-- The scalar symbol `w = div_{g_t}(bqN)`. -/
def shellDiv (o : Option (Fin 3)) (m : ℕ) : ℝ × Space → Sphere → ℝ := D.divN (D.lapseSymbol o m)

variable (hη : η ≤ C.tests.ηsym) {CTP : ℝ} (T : D.SignedTest CTP) {m j : ℕ} {h : Space → ℂ}

include hη T in
/-- The Cartesian derivative of `ρY` on a shell. -/
theorem slope_shell (o : Option (Fin 3)) (d : Datum (octave j) h) :
    ENNReal.ofReal ((2^j)⁻¹) * eLpNorm (cartSlope fun x =>
      (D.rho x : ℂ) * D.out (D.shellSymbol o m) h x) 2 (slabMeasure S) ≤
        ENNReal.ofReal (C.slopeShell CTP * D.e m) * eLpNorm h 2 volume := by
  have hδ : (0:ℝ) < 2^j := by positivity
  have d' := d.mono (octave_band j)
  obtain ⟨-,dr,nr⟩ := octave_shift d
  have dr' := dr.mono (octave_band j)
  have hq := D.shellSymbol_smooth o m
  obtain ⟨-,-,sr,-,-⟩ := D.shell_symbols hη o m
  have hA := zero_le_one.trans C.one_le_shellConstant
  have hV := (C.shell_nonneg CTP).2.2.1
  have hK : 0 < C.K := zero_lt_one.trans_le C.one_le_K
  have hN : eLpNorm h 2 volume = ENNReal.ofReal (eLpNorm h 2 volume).toReal :=
    (ENNReal.ofReal_toReal d.square.2.ne).symm
  set N := (eLpNorm h 2 volume).toReal with hN'
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have he := (D.e_pos m).le
  have hπ := Real.pi_pos.le
  let f : ℝ × Space → ℂ := fun x => (D.rho x : ℂ) * D.out (D.shellSymbol o m) h x
  let P : Fin 3 → ℝ × Space → ℂ := fun k => D.out (fun x θ =>
    spaceD (fun y => D.rho y * D.shellSymbol o m y θ) x (D.frame.E k x)) h
  let Q : Fin 3 → ℝ × Space → ℂ := fun k =>
    D.out (fun x θ => (D.b x θ)⁻¹ * D.shellComponent o m k x θ) (radialPower 1 h)
  have hib : SmoothAmp S fun x θ => (D.b x θ)⁻¹ :=
    D.lapse_smooth.inv fun x hx θ => (D.lapse_pos hx θ).ne'
  have aP (k : Fin 3) : AEStronglyMeasurable (P k) D.dV₀ := D.out_aesm hδ (sr.own k).smooth d'
  have aQ (k : Fin 3) : AEStronglyMeasurable (Q k) D.dV₀ :=
    D.out_aesm hδ (hib.mul (D.shellComponent_own hη o m k).smooth) dr'
  -- the derivatives along the frame
  have h1 (x : ℝ × Space) (hx : x.1 ∈ Icc 0 S) (k : Fin 3) : spaceD f x (D.frame.E k x) =
      P k x - Complex.I * ((D.rho x : ℂ) * Q k x) := by
    have h2 : spaceD f x = spaceD (D.out (fun x θ => D.rho x * D.shellSymbol o m x θ) h) x :=
      spaceD_slice fun y => (D.out_scale (D.rho (x.1,y)) h fun θ => rfl).symm
    rw [h2]
    refine ((D.out_regular hδ sr.smooth d').2 x hx (D.frame.E k x)).trans ?_
    refine congrArg (fun t => P k x - Complex.I * t) (D.out_scale (D.rho x) _ fun θ => ?_)
    change (D.b x θ)⁻¹ * D.datum.slab.slice x (D.N x θ) (D.frame.E k x) *
      (D.rho x * D.shellSymbol o m x θ) = D.rho x * ((D.b x θ)⁻¹ *
        (D.shellSymbol o m x θ * D.datum.slab.slice x (D.N x θ) (D.frame.E k x)))
    ring
  have h3 : eLpNorm (cartSlope f) 2 D.dV₀ ≤ ENNReal.ofReal (3 * C.K) *
      ∑ k, (eLpNorm (P k) 2 D.dV₀ + ENNReal.ofReal (C.K ^ 2) * eLpNorm (Q k) 2 D.dV₀) := by
    have h4 : eLpNorm (cartSlope f) 2 D.dV₀ ≤ ENNReal.ofReal (3 * C.K) *
        eLpNorm (∑ k, fun x => ‖P k x‖ + C.K ^ 2 * ‖Q k x‖) 2 D.dV₀ := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (D.flat_mem.mono fun x hx => ?_) 2
      have h5 : 0 ≤ ∑ k, (‖P k x‖ + C.K ^ 2 * ‖Q k x‖) :=
        Finset.sum_nonneg fun _ _ => by positivity
      rw [Real.norm_of_nonneg (cartSlope_nonneg f x),Finset.sum_apply,Real.norm_of_nonneg h5]
      refine (D.cartSlope_frame D.frame hx f).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ => ?_) (by positivity))
      rw [h1 x hx k]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul,Complex.norm_I,one_mul,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (D.rho_pos hx).le]
      exact mul_le_mul_of_nonneg_right (D.rho_bounds hx).2 (norm_nonneg _)
    refine h4.trans (mul_le_mul' le_rfl ?_)
    refine (eLpNorm_sum_le (fun k _ => (aP k).norm.add ((aQ k).norm.const_mul _))
      one_le_two).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (eLpNorm_add_le (aP k).norm ((aQ k).norm.const_mul _) one_le_two).trans
      (add_le_add (eLpNorm_norm (P k)).le ?_)
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) 2
    rw [Real.norm_of_nonneg (by positivity)]
  have bP (k : Fin 3) : eLpNorm (P k) 2 D.dV₀ ≤
      ENNReal.ofReal (4 * Real.pi * (C.shellConstant * D.e m) * (2*2^j) * N) := by
    refine ((sr.own k).out_band hδ d').1.trans_eq ?_
    rw [ENNReal.ofReal_mul (q := N) (by positivity),← hN]
  have bQ (k : Fin 3) : eLpNorm (Q k) 2 D.dV₀ ≤
      ENNReal.ofReal (2 * C.vectorShell CTP * D.e m * (2*2^j * N)) :=
    (D.lapse_shell hη T o dr k).2.trans
      (ofReal_chain (by positivity) (by positivity) (hN ▸ nr))
  have h6 : eLpNorm (cartSlope f) 2 (slabMeasure S) ≤ ENNReal.ofReal (C.K * (3 * C.K * (3 *
      (4 * Real.pi * (C.shellConstant * D.e m) * (2*2^j) * N +
        C.K ^ 2 * (2 * C.vectorShell CTP * D.e m * (2*2^j * N)))))) := by
    refine (D.slab_norm_le _).trans ?_
    rw [ENNReal.ofReal_mul hK.le]
    refine mul_le_mul' le_rfl (h3.trans ?_)
    rw [ENNReal.ofReal_mul (p := 3 * C.K) (by positivity)]
    refine mul_le_mul' le_rfl ?_
    refine (Finset.sum_le_sum fun k _ => add_le_add (bP k) (mul_le_mul' le_rfl (bQ k))).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_add (by positivity) (by positivity),
      show ((3:ℕ):ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  refine (mul_le_mul' le_rfl h6).trans_eq ?_
  rw [hN,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg (C.shell_nonneg CTP).2.2.2 he)]
  congr 1
  rw [PhysicalChoices.slopeShell]
  field_simp
  ring

end PhysicalData

/-- **Lemma** `st:fd147-1:tensor-annuli`. The multiplier `m = 1` is `o = none` and
`m = g_t(N,E_k)` is `o = some k`. With `q = m a_p` the symbols are `D.shellSymbol o m` for `q`,
`D.lapseSymbol o m` for `bq` and `D.shellDiv o m` for `w = div_{g_t}(bqN)`. The density
`ρ = √det g_t` is `D.rho`, and `cartSlope` is the length of the Cartesian derivative. The input is
a class of `L²(dξ)` which vanishes almost everywhere off `I_j`. -/
theorem PhysicalData.tensor_annuli (C : PhysicalChoices p) {CTP : ℝ} (_ : 0 ≤ CTP) :
    ∃ Ct : ℝ, 1 ≤ Ct ∧ ∀ {S η : ℝ} (D : PhysicalData C S η), η ≤ C.tests.ηsym →
      D.SignedTest CTP → ∀ (o : Option (Fin 3)) (m : ℕ),
        D.ownNorm (fun x θ => ‖D.shellDiv o m x θ‖ₑ) ≤ ENNReal.ofReal (Ct * D.e m) ∧
        ∀ (j : ℕ) (h : Space → ℂ), MemLp h 2 volume → (∀ᵐ ξ, ξ ∉ octave j → h ξ = 0) →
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
            D.out (D.shellDiv o m) (inversePower 1 h) x - Complex.I * Y x := by
  obtain ⟨-,-,hV,hL⟩ := C.shell_nonneg CTP
  have hA := C.one_le_shellConstant
  refine ⟨C.shellConstant + 6 * C.vectorShell CTP + C.slopeShell CTP,by linarith,
    fun {S η} D hη T o m => ⟨?_,fun j h hh h0 => ?_⟩⟩
  · obtain ⟨-,-,-,-,h1⟩ := D.shell_symbols hη o m
    refine h1.le.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (D.e_pos m).le))
    linarith
  · have hδ : (0:ℝ) < 2^j := by positivity
    obtain ⟨g,d,h1⟩ := exists_octave_datum hh h0
    have d' := d.mono (octave_band j)
    obtain ⟨⟨di,-⟩,-⟩ := octave_shift d
    have di' := di.mono (octave_band j)
    have h2 : inversePower 1 h =ᵐ[volume] inversePower 1 g := by
      filter_upwards [h1] with ξ hξ
      rw [inversePower,inversePower,hξ]
    have hq := D.shellSymbol_smooth o m
    have hb : SmoothAmp S (D.lapseSymbol o m) := D.lapse_smooth.mul hq
    intro Y J
    have eY : Y = D.out (D.shellSymbol o m) g := D.out_congr h1 _
    have eJ : J = D.vectorOut (D.lapseSymbol o m) (inversePower 1 g) := D.synth_congr h2 _
    have eV : D.vectorOut (D.lapseSymbol o m) h = D.vectorOut (D.lapseSymbol o m) g :=
      D.synth_congr h1 _
    have ew : D.out (D.shellDiv o m) (inversePower 1 h) =
        D.out (D.shellDiv o m) (inversePower 1 g) := D.out_congr h2 _
    rw [eY,eJ,eV,ew,eLpNorm_congr_ae h1]
    refine ⟨⟨(D.out_regular hδ hq d').1,fun x _ hx =>
        D.out_off (fun θ => D.shellSymbol_off o m hx.le θ) g⟩,?_,
      ⟨D.vectorOut_regular hδ hb di',fun x _ hx => ?_⟩,fun x hx => ?_⟩
    · refine (add_le_add (D.length_shell hη T o d) (D.slope_shell hη T o d)).trans ?_
      rw [← add_mul,← ENNReal.ofReal_add (mul_nonneg (by linarith) (D.e_pos m).le)
        (mul_nonneg hL (D.e_pos m).le),← add_mul]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
        (D.e_pos m).le)) le_rfl
      linarith
    · refine D.synth_zero (fun θ => ?_) _
      rw [lapseSymbol,D.shellSymbol_off o m hx.le θ,mul_zero]
      ext i
      rw [scaled_apply,Complex.ofReal_zero,zero_mul]
      rfl
    · rw [D.vectorOut_div hδ hb di' hx,radial_inverse hδ d']
      refine congrArg (fun t => D.out (D.shellDiv o m) (inversePower 1 g) x - Complex.I * t)
        (D.out_amplitude (fun θ => ?_) g)
      exact inv_mul_cancel_left₀ (D.lapse_pos hx θ).ne' _

end Curvature.Aggregation
