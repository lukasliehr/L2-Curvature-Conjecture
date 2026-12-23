import Curvature.Aggregation.OrientedGram.CrossSection
import Curvature.Aggregation.TensorCoarea.Observer

/-!
# Signed physical angular gradient form

Lemma `st:p1-pullback:cross`. The pointwise bound of `st:fd136-3:cross-synthesis` is integrated for
`dV = n dt dμ_t`. The function `g = λ⁻¹h` has the radial transform `H` with multiplier one, so the
row of the tensor coarea lemma before the angular Cauchy--Schwarz inequality bounds the integral of
`R_rad` by `2π sup(n b) C_P² e² ‖h₀‖²`. With `K_N = 16/15` the constant is at most `56π²C_P²`.
-/

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ENNReal Manifold Real RealInnerProductSpace Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere σ)
open CapInputs (pairDensity pairing)
open Initial.RadialPlancherel (Z input input_one mass energy profile weighted φ)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open OrientedGram
open Slab (side)
open SpectralSum (closedSlab mem_closedSlab)
open TensorCoarea (Moment moment ofPhase)
open TensorCoarea.LevelSlab (BorelLength)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p}

namespace CrossData

variable (d : CrossData C)

/-! ### The reduced datum `λ⁻¹h` -/

/-- The function `g = λ⁻¹h`, zero at the origin. -/
def reduced : Space → ℂ := input inverseRadius d.choice.h

theorem reduced_origin : d.reduced 0 = 0 := by
  rw [reduced,input_inverse,norm_zero,Complex.ofReal_zero,inv_zero,zero_mul]

theorem reduced_input : input 1 d.reduced = d.reduced := by
  funext ξ
  by_cases hξ : ξ = 0
  · rw [hξ,reduced_origin,input,reduced_origin,mul_zero]
  · exact input_one _ hξ

/-- The radial transform of `g` with multiplier one is `H`, with the same exceptional angles. -/
theorem reduced_transform (v : ℝ) (θ : Sphere) : Spectral.F d.reduced v θ = d.H v θ := by
  have h : φ 1 d.reduced = φ inverseRadius d.choice.h := by
    funext w r
    rw [φ,d.reduced_input]
    rfl
  have hZ : Z 1 d.reduced = Z inverseRadius d.choice.h := by
    simp only [Z,mass,energy,h]
  rw [Spectral.F,H,radialH,profile,profile,h,hZ]

theorem reduced_weighted : (fun ξ : Space => ‖ξ‖ • d.reduced ξ) = d.choice.h :=
  weighted_inverse (d.datum.origin (Spectral.annulus_support d.Λ_pos))

theorem reduced_moment : Moment univ d.reduced ∧
    moment d.reduced = eLpNorm d.choice.h 2 volume := by
  refine ⟨⟨?_,fun ξ _ h => (h (mem_univ _)).elim,d.radial.first,d.radial.second⟩,?_⟩
  · exact Initial.RadialPlancherel.input_measurable d.radial.multiplier d.radial.borel
  · rw [moment,d.reduced_weighted]

/-! ### The angular square and the coarea row -/

/-- The level slab of the phase of the prefix. -/
abbrev levels := ofPhase d.X.phase

theorem square_eq (x : Event) : d.radialSquare x =
    d.levels.square univ d.reduced (fun q θ => ‖d.P q θ‖ₑ) x := by
  rw [radialSquare,TensorCoarea.LevelSlab.square,TensorCoarea.angularSquare,
    Measure.restrict_univ]
  refine lintegral_congr fun θ => ?_
  rw [d.W_square,d.reduced_transform]
  rfl

theorem gradient_borel : BorelLength (Icc 0 d.S) univ fun q θ => ‖d.P q θ‖ₑ := by
  have h : MeasurableSet ((Icc 0 d.S ×ˢ (univ : Set Space)) ×ˢ (univ : Set Sphere)) :=
    (measurableSet_Icc.prod .univ).prod .univ
  have h₁ : ContinuousOn (fun z : Event × Sphere => d.P z.1 z.2)
      ((Icc 0 d.S ×ˢ (univ : Set Space)) ×ˢ (univ : Set Sphere)) :=
    (d.X.gradientVec_smooth d.choice.r).continuousOn
  exact TensorCoarea.indicator_borel h (continuousOn_iff_continuous_restrict.mp h₁).measurable.enorm

/-- The supremum `sup_{X,ω} n b_ω` over the prefix. -/
def lapseSup : ℝ :=
  ⨆ z : ↥(closedSlab d.S) × Sphere, d.X.datum.slab.n z.1 * d.X.b z.1 z.2

/-- `n b_ω ≤ 1 + κ/2 = 129/128`. -/
theorem lapse_le {x : Event} (hx : x.1 ∈ Icc 0 d.S) (θ : Sphere) :
    0 ≤ d.X.datum.slab.n x * d.X.b x θ ∧ d.X.datum.slab.n x * d.X.b x θ ≤ 129/128 := by
  obtain ⟨h₁,h₂⟩ := d.X.background.2.2.1 x.1 hx x.2
  have h₃ : -(1/64/2) ≤ d.X.b x θ - 1 ∧ d.X.b x θ - 1 ≤ 1/64/2 := abs_le.mp (d.X.near x hx θ)
  have h₄ : 0 ≤ d.X.b x θ := by linarith [h₃.1]
  exact ⟨mul_nonneg (by linarith) h₄,
    (mul_le_of_le_one_left h₄ h₂).trans (by linarith [h₃.2])⟩

theorem lapseSup_le : d.lapseSup ≤ 129/128 :=
  Real.iSup_le (fun z => (d.lapse_le (mem_closedSlab.mp z.1.2) z.2).2) (by norm_num)

theorem le_lapseSup {x : Event} (hx : x.1 ∈ Icc 0 d.S) (θ : Sphere) :
    d.X.datum.slab.n x * d.X.b x θ ≤ d.lapseSup :=
  le_ciSup (f := fun z : ↥(closedSlab d.S) × Sphere => d.X.datum.slab.n z.1 * d.X.b z.1 z.2)
    ⟨129/128,forall_mem_range.mpr fun z => (d.lapse_le (mem_closedSlab.mp z.1.2) z.2).2⟩
    (⟨x,mem_closedSlab.mpr hx⟩,θ)

theorem lapseSup_nonneg : 0 ≤ d.lapseSup :=
  Real.iSup_nonneg fun z => (d.lapse_le (mem_closedSlab.mp z.1.2) z.2).1

theorem factor_le : d.levels.factor univ ≤ ENNReal.ofReal d.lapseSup :=
  iSup₂_le fun t ht => iSup_le fun x => iSup₂_le fun θ _ => ENNReal.ofReal_le_ofReal (by
    rw [TensorCoarea.ofPhase_b d.X.phase ht x]
    exact d.le_lapseSup (x := (t,x)) ht θ)

/-- The bound `‖Π_ω∇f_ω‖_{L²(H_{v,ω})} ≤ C_P e` on all faces. -/
def GradientBound (CP : ℝ) : Prop := ∀ (v : ℝ) (θ : Sphere),
  eLpNorm (fun x => d.X.datum.slab.length x (PhaseSlab.projN d.X.phase x θ
    (d.X.datum.slab.grad x fun y => d.X.f d.choice.r y θ))) 2 (d.X.faceMeasure v θ) ≤
      ENNReal.ofReal (CP * d.e)

theorem faces_le {CP : ℝ} (h : d.GradientBound CP) :
    d.levels.faceNorm univ (fun q θ => ‖d.P q θ‖ₑ) ≤ ENNReal.ofReal (CP * d.e) := by
  rw [TensorCoarea.ofPhase_faceNorm d.X.phase d.gradient_borel]
  refine iSup_le fun v => iSup₂_le fun θ _ => ?_
  refine le_trans (le_of_eq (eLpNorm_congr_enorm_ae ?_)) (h v θ)
  filter_upwards [PhaseSlab.face_ae d.X.phase (mem_univ θ) v] with x hx
  rw [enorm_eq_self,← SignedPrefix.norm_gradientVec hx.1 d.choice.r θ,enorm_norm]
  rfl

/-- The coarea row before the angular Cauchy--Schwarz inequality. -/
theorem radial_total {CP : ℝ} (h : d.GradientBound CP) :
    ∫⁻ x, d.radialSquare x ∂d.X.dV ≤ ENNReal.ofReal (2*π) *
      (ENNReal.ofReal d.lapseSup * ENNReal.ofReal (CP * d.e) ^ 2) *
        eLpNorm d.choice.h 2 volume ^ 2 := by
  have h₁ := d.levels.spacetime_row MeasurableSet.univ d.reduced_moment.1 d.gradient_borel
    (fun t ht x => (one_half_pos.trans_le (d.X.background.2.2.1 t ht x).1).le)
    (d.factor_le.trans_lt ENNReal.ofReal_lt_top).ne
  rw [TensorCoarea.LevelSlab.lintegral_spacetime_eq,TensorCoarea.ofPhase_slab,
    d.reduced_moment.2] at h₁
  rw [lintegral_congr fun x => d.square_eq x]
  refine h₁.trans ?_
  gcongr
  · exact d.factor_le
  · exact d.faces_le h

/-! ### The integrated bound -/

/-- The integral `I_o[C(VF)U(G)]` over the slab with `dV = n dt dμ_t` for the order `o = (ν,ν')`. -/
def crossRow (o : Sphere × Sphere) : ℂ :=
  pairing d.X.phase (d.system.η o.1) (d.system.η o.2) d.choice.h d.X.dV
    fun q z => secondRow d.X.phase d.F d.F q z 0

/-- `C_A = 2π K(c_m,C₁) K_N² sup(n b) C_P²` with `c_m = (r_*-2c_*)/K_N`, `C₁ = K_N(r_*+2c_*)` and
`K(c,C) = 8π(1+C/c)`. -/
def formConstant (K CP : ℝ) : ℝ :=
  2*π*Angular.angularConstant (C.caps.chordLower K) (C.caps.chordUpper K) * K ^ 2 *
    d.lapseSup * CP ^ 2

/-- `η²κ^{2p}‖h₀‖²` with `κ = 1/64`. -/
def energy : ℝ :=
  d.η ^ 2 * (1/64) ^ (2*d.choice.r) * (eLpNorm d.choice.h 2 volume).toReal ^ 2

theorem energy_eq : d.energy = d.e ^ 2 * (eLpNorm d.choice.h 2 volume).toReal ^ 2 := by
  rw [energy,e,SignedPrefix.e,mul_pow,← pow_mul,mul_comm d.choice.r 2]

theorem energy_nonneg : 0 ≤ d.energy := by
  rw [energy_eq]
  positivity

theorem angular_nonneg {K : ℝ} (hK : 1 ≤ K) :
    0 ≤ Angular.angularConstant (C.caps.chordLower K) (C.caps.chordUpper K) := by
  have h₁ := C.caps.c_mem
  have h₂ := C.caps.one_le_r
  have h₃ : 0 < C.caps.chordLower K :=
    div_pos (by linarith [h₁.2]) (zero_lt_one.trans_le hK)
  have h₄ : 0 ≤ C.caps.chordUpper K :=
    mul_nonneg (zero_le_one.trans hK) (by linarith [h₁.1])
  rw [Angular.angularConstant]
  positivity

/-- The real part of the sum is at most the integral of its positive part. -/
theorem sum_le_radial {K : ℝ} (hK : d.X.ChordConstant K)
    (h : ENNReal.ofReal
      (Angular.angularConstant (C.caps.chordLower K) (C.caps.chordUpper K) * K ^ 2) *
        ∫⁻ x, d.radialSquare x ∂d.X.dV ≠ ⊤) :
    ∑ o ∈ d.orders, (d.crossRow o).re ≤ (ENNReal.ofReal
      (Angular.angularConstant (C.caps.chordLower K) (C.caps.chordUpper K) * K ^ 2) *
        ∫⁻ x, d.radialSquare x ∂d.X.dV).toReal := by
  have hI : ∀ o ∈ d.orders, Integrable (d.crossSection o) d.X.dV := fun o ho =>
    (d.section_row hK ho).1.bulk_section
  have h₁ : ∑ o ∈ d.orders, (d.crossRow o).re =
      ∫ x, ∑ o ∈ d.orders, (d.crossSection o x).re ∂d.X.dV := by
    refine Eq.trans ?_ (integral_finsetSum d.orders (f := fun o x => (d.crossSection o x).re)
      fun o ho => (hI o ho).re).symm
    exact Finset.sum_congr rfl fun o ho => (integral_re (hI o ho)).symm
  have h₂ : Integrable (fun x => ∑ o ∈ d.orders, (d.crossSection o x).re) d.X.dV :=
    integrable_finsetSum _ fun o ho => (hI o ho).re
  rw [h₁,integral_eq_lintegral_pos_part_sub_lintegral_neg_part h₂]
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono h ?_)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [slabVolume_mem (D := d.X.datum.slab)] with x hx
  have h₃ := (d.cross_synthesis hK).2 x hx
  refine (ENNReal.ofReal_le_ofReal h₃).trans_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (angular_nonneg (C := C) hK.1) (sq_nonneg K)),
    ENNReal.ofReal_toReal (d.square_finite hx).ne]

/-- The bound with the constant `C_A` for every admissible `K_N` and `C_P`. -/
theorem form_bound {K CP : ℝ} (hK : d.X.ChordConstant K) (hP : 0 < CP) (h : d.GradientBound CP) :
    ∑ o ∈ d.orders, (d.crossRow o).re ≤ d.formConstant K CP * d.energy := by
  have h₁ : (eLpNorm d.choice.h 2 volume) ≠ ⊤ := d.datum.square.2.ne
  have h₂ := angular_nonneg (C := C) hK.1
  have h₃ : 0 ≤ CP * d.e := mul_nonneg hP.le (d.X.e_pos _).le
  have h₄ : ENNReal.ofReal (Angular.angularConstant (C.caps.chordLower K) (C.caps.chordUpper K) *
        K ^ 2) * ∫⁻ x, d.radialSquare x ∂d.X.dV ≤
      ENNReal.ofReal (d.formConstant K CP * d.energy) := by
    refine (mul_le_mul' le_rfl (d.radial_total h)).trans_eq ?_
    rw [← ENNReal.ofReal_toReal h₁,← ENNReal.ofReal_pow h₃,← ENNReal.ofReal_mul d.lapseSup_nonneg,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by have := d.lapseSup_nonneg; positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine congrArg ENNReal.ofReal ?_
    rw [formConstant,energy_eq]
    ring
  refine (d.sum_le_radial hK (h₄.trans_lt ENNReal.ofReal_lt_top).ne).trans ?_
  have h₅ : 0 ≤ d.formConstant K CP * d.energy := by
    have := d.lapseSup_nonneg
    have := d.energy_nonneg
    rw [formConstant]
    positivity
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₄).trans_eq (ENNReal.toReal_ofReal h₅)

/-- For `K_N = 16/15` one has `C_A ≤ 56π²C_P²`, independently of `r_*` and `c_*`. -/
theorem formConstant_le (CP : ℝ) : d.formConstant (16/15) CP ≤ 56*π^2*CP^2 := by
  have h₁ := C.caps.c_mem
  have h₂ := C.caps.one_le_r
  have h₃ : 0 < C.caps.r - 2*C.caps.c := by linarith [h₁.2]
  have h₄ : C.caps.chordUpper (16/15) / C.caps.chordLower (16/15) ≤ 256/135 := by
    rw [CapConstants.chordUpper,CapConstants.chordLower,div_div_eq_mul_div,div_le_iff₀ h₃]
    linarith [h₁.2]
  have h₅ : Angular.angularConstant (C.caps.chordLower (16/15)) (C.caps.chordUpper (16/15)) ≤
      24*π := by
    rw [Angular.angularConstant]
    nlinarith [Real.pi_pos]
  have h₆ := angular_nonneg (C := C) (K := 16/15) (by norm_num)
  have h₇ : Angular.angularConstant (C.caps.chordLower (16/15)) (C.caps.chordUpper (16/15)) *
      d.lapseSup ≤ 24*π*(129/128) :=
    mul_le_mul h₅ d.lapseSup_le d.lapseSup_nonneg (by positivity)
  have h₈ : 0 ≤ 2*π*(16/15)^2*CP^2 := by positivity
  calc d.formConstant (16/15) CP = 2*π*(16/15)^2*CP^2 *
        (Angular.angularConstant (C.caps.chordLower (16/15)) (C.caps.chordUpper (16/15)) *
          d.lapseSup) := by rw [formConstant]; ring
    _ ≤ 2*π*(16/15)^2*CP^2 * (24*π*(129/128)) := mul_le_mul_of_nonneg_left h₇ h₈
    _ ≤ 56*π^2*CP^2 := by nlinarith [sq_nonneg (π*CP)]

/-- **Lemma** `st:p1-pullback:cross`. For every datum of the signed angular form, every two-sided
chord constant `K_N ≥ 1` of the slab and every `C_P > 0` with `‖Π_ω∇f_ω‖_{L²(H_{v,ω})} ≤ C_P e` on
all faces, the integrals `I_o[C(VF)U(G)]` of the separated orders in `Γ(Ω)` converge absolutely and
`∑ Re I_o[C(VF)U(G)] ≤ C_A η²κ^{2p}‖h₀‖²` with `C_A = 2πK(c_m,C₁)K_N² sup(n b)C_P²`. The number
`16/15` is such a chord constant, and with it `C_A = 56π²C_P²` is also possible. -/
theorem cross_form : d.X.ChordConstant (16/15) ∧
    ∀ CP : ℝ, 0 < CP → d.GradientBound CP →
      (∀ K, d.X.ChordConstant K →
        (∀ o ∈ d.orders, AbsoluteRow d.X.phase (d.system.η o.1) (d.system.η o.2) d.choice.h
          fun q z => secondRow d.X.phase d.F d.F q z 0) ∧
        ∑ o ∈ d.orders, (d.crossRow o).re ≤ d.formConstant K CP * d.energy) ∧
      ∑ o ∈ d.orders, (d.crossRow o).re ≤ 56*π^2*CP^2 * d.energy :=
  ⟨d.chord,fun CP hP h => ⟨fun _ hK => ⟨fun _ ho => (d.section_row hK ho).1,
      d.form_bound hK hP h⟩,
    (d.form_bound d.chord hP h).trans
      (mul_le_mul_of_nonneg_right (d.formConstant_le CP) d.energy_nonneg)⟩⟩

end CrossData

end Curvature.Aggregation
