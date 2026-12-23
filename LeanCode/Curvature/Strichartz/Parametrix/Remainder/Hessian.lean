import Curvature.Strichartz.Parametrix.Operators
import Curvature.Strichartz.Parametrix.Remainder.Levels
import Curvature.Strichartz.Parametrix.Remainder.Radial

/-!
# The Hessian remainder of the energy bridge

Lemma `st:strichartz-energy-bridge:hessian-fixed-time`, the bound in `L²(Σ_t)` at every time from
the section hypothesis `(Ht)`, and Lemma `st:strichartz-energy-bridge:hessian-L4`, the bound in
`L⁴(𝓜)` from the face hypothesis `(H4)`. Both use the angular square of the amplitude integral, a
disintegration over the levels at a fixed angle and the radial Plancherel identity.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Real Manifold Topology
noncomputable section

universe w

namespace Curvature.Strichartz

open Angular (Space Sphere σ)
open Harmonic (X)
open Restart.Completed.Annular (phaseIntegral)
open Sobolev (Domain)
open Temporal (Leaf inclusion)
open Aggregation.Spectral (F Support Datum annulus annulus_support synthesis exists_representative
  classes)
open Aggregation.TensorCoarea (Moment moment angularSquare angularSquare_le)
open Remainder

local notation "A₄" => 𝓡∂ 4

/-- The amplitude integral is the synthesis at the point. -/
theorem phaseIntegral_synthesis {Y : Type*} (u : Y × Sphere → ℝ) (a : Y × Sphere → ℂ)
    (f : Domain 3 → ℂ) (y : Y) :
    phaseIntegral u a f y = synthesis (fun θ => u (y,θ)) (fun θ => a (y,θ)) f := by
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [Restart.Completed.Annular.integrand,Aggregation.Spectral.integrand]
  split_ifs
  · rfl
  · rw [smul_eq_mul,Complex.ofReal_mul,mul_assoc Complex.I]
    ring

/-- A square integrable function which vanishes almost everywhere off a Borel set has a Borel
representative which vanishes off the set. -/
theorem exists_datum {E : Set Space} (hE : MeasurableSet E) {f : Domain 3 → ℂ}
    (hf : MemLp f 2 volume) (hs : ∀ᵐ ξ, ξ ∉ E → f ξ = 0) :
    ∃ k : Space → ℂ, Datum E k ∧ k =ᵐ[volume] f := by
  have hc : hf.toLp f ∈ classes E := by
    change ∀ᵐ ξ, ξ ∉ E → hf.toLp f ξ = 0
    filter_upwards [hf.coeFn_toLp,hs] with ξ h₁ h₂ hξ
    rw [h₁,h₂ hξ]
  obtain ⟨k,hk⟩ := exists_representative hE ⟨_,hc⟩
  exact ⟨k,hk.datum,hk.ae_eq.trans hf.coeFn_toLp⟩

theorem enorm_real (x : ℝ) : ‖(x:ℂ)‖ₑ = ‖x‖ₑ := by
  rw [← ofReal_norm,Complex.norm_real,ofReal_norm]

theorem radialPower_congr {f f' : Domain 3 → ℂ} (m : ℕ) (he : f =ᵐ[volume] f') :
    radialPower m f =ᵐ[volume] radialPower m f' :=
  he.mono fun ξ hξ => by simp only [radialPower,hξ]

/-- The moment of `λf` is the norm of `λ²f`. -/
theorem moment_power (f : Domain 3 → ℂ) :
    moment (radialPower 1 f) = spectralNorm (radialPower 2 f) := by
  refine congrArg (fun q => eLpNorm q 2 volume) (funext fun ξ => ?_)
  simp only [radialPower,Complex.real_smul]
  ring

/-- The constant `C_(3)` of the Hessian remainder. -/
def remainderConstant (Cb C₄ : ℝ≥0) : ℝ :=
  4 * (4*π)^(1/2:ℝ) * (3*π)^(1/4:ℝ) * (Cb:ℝ)^(1/4:ℝ) * C₄

/-- The constant of the first inequality of the Hessian remainder on the annulus at `μ`. -/
def annulusConstant (Cb C₄ : ℝ≥0) (μ : ℝ) : ℝ :=
  (Cb:ℝ)^(1/4:ℝ) * C₄ * (3*π*μ)^(1/4:ℝ) * (4*π)^(1/2:ℝ)

theorem annulusConstant_fourth (Cb C₄ : ℝ≥0) {μ : ℝ} (hμ : 0 < μ) :
    ENNReal.ofReal (annulusConstant Cb C₄ μ)^4 = ENNReal.ofReal (4*π)^2 *
      ENNReal.ofReal (3*μ/2) * (ENNReal.ofReal (2*π) * (Cb * (C₄:ℝ≥0∞)^4)) := by
  have hr (x : ℝ) (hx : 0 ≤ x) : (x^(1/4:ℝ))^4 = x := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx]
    norm_num
  have hs (x : ℝ) (hx : 0 ≤ x) : (x^(1/2:ℝ))^4 = x^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx,← Real.rpow_natCast]
    norm_num
  have hπ : 0 < π := Real.pi_pos
  rw [← ENNReal.ofReal_coe_nnreal (p := Cb),← ENNReal.ofReal_coe_nnreal (p := C₄),
    ← ENNReal.ofReal_pow C₄.coe_nonneg,← ENNReal.ofReal_pow (by positivity : 0 ≤ 4*π),
    ← ENNReal.ofReal_mul Cb.coe_nonneg,← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*π),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (4*π)^2),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_pow (by unfold annulusConstant; positivity)]
  congr 1
  rw [annulusConstant,mul_pow,mul_pow,mul_pow,hr _ Cb.coe_nonneg,hr _ (by positivity),
    hs _ (by positivity)]
  ring

theorem annulusConstant_le (Cb C₄ : ℝ≥0) {μ : ℝ} (hμ : 0 < μ) :
    annulusConstant Cb C₄ μ * (4*μ^2) = remainderConstant Cb C₄ * μ^(9/4:ℝ) := by
  have hπ : 0 < π := Real.pi_pos
  have h₁ : (3*π*μ)^(1/4:ℝ) = (3*π)^(1/4:ℝ) * μ^(1/4:ℝ) :=
    Real.mul_rpow (by positivity) hμ.le
  have h₂ : μ^(9/4:ℝ) = μ^(1/4:ℝ) * μ^2 := by
    rw [show (9/4:ℝ) = 1/4 + 2 by norm_num,Real.rpow_add hμ,Real.rpow_two]
  rw [annulusConstant,remainderConstant,h₁,h₂]
  ring

/-- The constant `2√2 π C_b^{1/2} C_H` of the bound at a fixed time. -/
def sliceConstant (Cb CH : ℝ≥0) : ℝ := 2*√2*π*(Cb:ℝ)^(1/2:ℝ)*CH

theorem sliceConstant_square (Cb CH : ℝ≥0) : ENNReal.ofReal (sliceConstant Cb CH)^2 =
    ENNReal.ofReal (4*π) * (ENNReal.ofReal (2*π) * (Cb * (CH:ℝ≥0∞)^2)) := by
  have hπ : 0 < π := Real.pi_pos
  rw [← ENNReal.ofReal_coe_nnreal (p := Cb),← ENNReal.ofReal_coe_nnreal (p := CH),
    ← ENNReal.ofReal_pow CH.coe_nonneg,← ENNReal.ofReal_mul Cb.coe_nonneg,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*π),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4*π),
    ← ENNReal.ofReal_pow (by unfold sliceConstant; positivity)]
  congr 1
  have hb₂ : ((Cb:ℝ)^(1/2:ℝ))^2 = Cb := by
    rw [← Real.rpow_natCast,← Real.rpow_mul Cb.coe_nonneg]
    norm_num
  have h2 : √2^2 = (2:ℝ) := Real.sq_sqrt two_pos.le
  calc sliceConstant Cb CH^2 = 4*√2^2*π^2*((Cb:ℝ)^(1/2:ℝ))^2*CH^2 := by
        rw [sliceConstant]
        ring
    _ = _ := by
        rw [hb₂,h2]
        ring

/-- The datum `λ⁻¹f` of an annular function has a representative with the moments needed for the
synthesis, and its moment is the norm of `f`. -/
theorem exists_inverse {f : Domain 3 → ℂ} (hf : Annular f) : ∃ k₀ : Space → ℂ,
    Moment univ (fun ξ => (‖ξ‖:ℂ)⁻¹ * k₀ ξ) ∧ k₀ =ᵐ[volume] f ∧
      moment (fun ξ => (‖ξ‖:ℂ)⁻¹ * k₀ ξ) = spectralNorm f := by
  obtain ⟨r₁,r₂,hr₁,hr₂,hA⟩ := hf.support
  let E : Set Space := {ξ | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂}
  have hE : Support E := by
    refine ⟨(isCompact_closedBall (0:Space) r₂).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun ξ hξ =>
          mem_closedBall_zero_iff.mpr hξ.2,fun h₀ => ?_⟩
    have h₁ : r₁ ≤ ‖(0:Space)‖ := h₀.1
    rw [norm_zero] at h₁
    exact absurd h₁ (not_le.mpr hr₁)
  obtain ⟨k₀,d₀,he⟩ := exists_datum hE.compact.measurableSet hf.memLp hA
  have hm : Measurable fun ξ : Space => (‖ξ‖:ℂ)⁻¹ :=
    (Complex.measurable_ofReal.comp measurable_norm).inv
  have d : Datum E fun ξ => (‖ξ‖:ℂ)⁻¹ * k₀ ξ := (d₀.mul hm (C := r₁⁻¹) fun ξ hξ => by
    rw [norm_inv,Complex.norm_real,norm_norm]
    exact inv_anti₀ hr₁ hξ.1).1
  refine ⟨k₀,.of_datum hE d fun _ _ hn => absurd (mem_univ _) hn,he,?_⟩
  refine (eLpNorm_congr_ae (.of_forall fun ξ => ?_)).trans (eLpNorm_congr_ae he)
  change ‖ξ‖ • ((‖ξ‖:ℂ)⁻¹ * k₀ ξ) = k₀ ξ
  by_cases h₀ : ξ = 0
  · rw [h₀,d₀.origin hE,mul_zero,smul_zero]
  · rw [Complex.real_smul,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h₀))]

section Slab

variable {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField A₄ M} {J : Time.Domain} {t : M → ℝ} {a b : ℝ}
    {o : DivCurl.TimeOrientation A₄ g} [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] (h : Atoms.FramedSlab g J t a b o)
    {τ : ℝ} {u : M × Sphere → ℝ} (U : Phase A₄ g t τ u) {Cb : ℝ≥0}
    (hb : ∀ p θ, U.b p θ ≤ Cb)

attribute [local instance] Atoms.FramedSlab.countable

include U in
omit [IsManifold (𝓡∂ 4) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem Phase.continuous : Continuous u := (Coarea.scalar_contMDiff U.smooth).continuous

include U in
omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem Phase.hessian_continuous (C : Connection.Setting A₄ g t) (i k : Fin 3) :
    Continuous (frameH C u i k) :=
  (Coarea.scalar_contMDiff (frameH_smooth C U.smooth i k)).continuous

include hb

/-- The fourth power bound for any continuous real amplitude. -/
theorem Phase.amplitude_fourth {H : M × Sphere → ℝ} (hH : Continuous H) {C₄ : ℝ≥0}
    (h₄ : ∀ θ v, eLpNorm (fun p => H (p,θ)) 4 (U.faceMeasure h θ v) ≤ C₄) {μ : ℝ} (hμ : 0 < μ)
    {k : Space → ℂ} (d : Datum (annulus μ) k) :
    spaceNorm h 4 (phaseIntegral u (fun x => (H x : ℂ)) k) ≤
      ENNReal.ofReal (annulusConstant Cb C₄ μ) * moment k := by
  have m := annulus_moment hμ d
  have hu := U.continuous
  have hx (p : M) : Continuous fun θ : Sphere => (p,θ) := continuous_const.prodMk continuous_id
  let ρ : M → Sphere → ℝ≥0∞ := fun p θ => ‖H (p,θ)‖ₑ^2
  have hρ : Measurable (Function.uncurry ρ) := hH.measurable.enorm.pow_const 2
  haveI := (h.slab.slab.dV_properties (EuclideanSpace.basisFun (Fin 4) ℝ)).2.2
  haveI : SFinite h.slab.spaceVolume := inferInstanceAs (SFinite (h.slab.slab.dV _))
  have h₁ (p : M) : ‖phaseIntegral u (fun x => (H x : ℂ)) k p‖ₑ^4 ≤
      ENNReal.ofReal (4*π)^2 * (ENNReal.ofReal (3*μ/2) * moment k^2) *
        angularSquare univ k (fun p θ => u (p,θ)) ρ p := by
    rw [phaseIntegral_synthesis]
    refine (synthesis_fourth (hu.comp (hx p))
      (Complex.continuous_ofReal.comp (hH.comp (hx p))) hμ d).trans_eq ?_
    exact congrArg _ (lintegral_congr fun θ => by
      rw [Function.comp_apply,enorm_real]
      rfl)
  have h₂ := angularSquare_le (μ := h.slab.spaceVolume) (E := univ) .univ m
    (φ := fun p θ => u (p,θ)) (ρ := ρ) hu.measurable hρ (C := Cb * (C₄:ℝ≥0∞)^4)
    fun θ _ ψ hψ => U.face_levels h hb θ (ρ := fun p => ρ p θ)
      (hρ.comp (measurable_id.prodMk measurable_const)) (fun v => by
        refine Eq.trans_le ?_ (pow_le_pow_left' (h₄ θ v) 4)
        rw [norm_fourth]
        exact lintegral_congr fun p => (pow_mul _ 2 2).symm) hψ
  refine le_of_fourth ?_
  rw [spaceNorm,norm_fourth,mul_pow,annulusConstant_fourth Cb C₄ hμ]
  refine (lintegral_mono h₁).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top m.moment_lt.ne)))]
  refine (mul_le_mul_right h₂ _).trans_eq ?_
  ring

/-- **Lemma** `st:strichartz-energy-bridge:hessian-L4`. For data on the annulus
`μ/2 ≤ |ξ| ≤ 2μ` the amplitude integral of `H_{ik}` with datum `λf` is in `L⁴(d𝓜)`, with the bounds
by `‖λ²f‖₂` and by `μ^{9/4}‖f‖₂`. -/
theorem Phase.hessian_fourth {C₄ : ℝ≥0} (H : Inputs.H4 h U C₄) {μ : ℝ} (hμ : 0 < μ)
    {f : Domain 3 → ℂ} (hf : MemLp f 2 volume)
    (hs : ∀ᵐ ξ, ‖ξ‖ ∉ Icc (μ/2) (2*μ) → f ξ = 0) (i k : Fin 3) :
    MemLp (phaseIntegral u (fun x => (frameH h.setting u i k x : ℂ)) (radialPower 1 f)) 4
        h.slab.spaceVolume ∧
      spaceNorm h 4 (phaseIntegral u (fun x => (frameH h.setting u i k x : ℂ))
          (radialPower 1 f)) ≤
        ENNReal.ofReal (annulusConstant Cb C₄ μ) * spectralNorm (radialPower 2 f) ∧
      ENNReal.ofReal (annulusConstant Cb C₄ μ) * spectralNorm (radialPower 2 f) ≤
        ENNReal.ofReal (remainderConstant Cb C₄ * μ^(9/4:ℝ)) * spectralNorm f := by
  obtain ⟨k₀,d₀,he⟩ := exists_datum (annulus_support hμ).compact.measurableSet hf
    (hs.mono fun ξ h₁ hξ => h₁ hξ)
  have hm : Measurable fun ξ : Space => (‖ξ‖:ℂ)^1 :=
    (Complex.measurable_ofReal.comp measurable_norm).pow_const 1
  have d : Datum (annulus μ) (radialPower 1 k₀) := (d₀.mul hm (C := 2*μ) fun ξ hξ => by
    rw [pow_one,Complex.norm_real,norm_norm]
    exact hξ.2).1
  have he₁ := radialPower_congr 1 he
  have hH := U.hessian_continuous h.setting i k
  have hA : phaseIntegral u (fun x => (frameH h.setting u i k x : ℂ)) (radialPower 1 f) =
      phaseIntegral u (fun x => (frameH h.setting u i k x : ℂ)) (radialPower 1 k₀) :=
    phaseIntegral_congr he₁.symm
  have h₁ := U.amplitude_fourth h hb hH (fun θ v => H i k θ v) hμ d
  have h₂ : moment (radialPower 1 k₀) = spectralNorm (radialPower 2 f) :=
    (moment_power k₀).trans (eLpNorm_congr_ae (radialPower_congr 2 he))
  rw [h₂,← hA] at h₁
  have h₃ : spectralNorm (radialPower 2 f) ≤ ENNReal.ofReal (4*μ^2) * spectralNorm f := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hs.mono fun ξ hξ => ?_) 2
    rw [radialPower,norm_mul,norm_pow,Complex.norm_real,norm_norm]
    by_cases hn : ‖ξ‖ ∈ Icc (μ/2) (2*μ)
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (pow_le_pow_left₀ (norm_nonneg _) hn.2 2).trans_eq (by ring)
    · rw [hξ hn,norm_zero,mul_zero,mul_zero]
  have h₄ : ENNReal.ofReal (annulusConstant Cb C₄ μ) * spectralNorm (radialPower 2 f) ≤
      ENNReal.ofReal (remainderConstant Cb C₄ * μ^(9/4:ℝ)) * spectralNorm f := by
    refine (mul_le_mul_right h₃ _).trans_eq ?_
    have h₀ : 0 ≤ annulusConstant Cb C₄ μ := by unfold annulusConstant; positivity
    rw [← mul_assoc,← ENNReal.ofReal_mul h₀,annulusConstant_le Cb C₄ hμ]
  refine ⟨⟨?_,(h₁.trans h₄).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩,h₁,h₄⟩
  rw [hA]
  exact (phaseIntegral_continuous U.continuous (Complex.continuous_ofReal.comp hH)
    (annulus_moment hμ d).first).aestronglyMeasurable

/-- The dyadic form of Lemma `st:strichartz-energy-bridge:hessian-L4`, for the pieces
`f_j = ψ(2^{-j}|ξ|) f`. -/
theorem Phase.hessian_dyadic {C₄ : ℝ≥0} (H : Inputs.H4 h U C₄) (P : Profile) (j : ℕ)
    {f : Domain 3 → ℂ} (hf : MemLp (P.piece f j) 2 volume) (i k : Fin 3) :
    spaceNorm h 4 (phaseIntegral u (fun x => (frameH h.setting u i k x : ℂ))
        (radialPower 1 (P.piece f j))) ≤
      ENNReal.ofReal (remainderConstant Cb C₄ * 2^(9*j/4:ℝ)) * spectralNorm (P.piece f j) ∧
    ENNReal.ofReal (remainderConstant Cb C₄ * 2^(9*j/4:ℝ)) * spectralNorm (P.piece f j) ≤
      ENNReal.ofReal (remainderConstant Cb C₄ * 2^(5*j/2:ℝ)) * spectralNorm (P.piece f j) := by
  have hμ : (0:ℝ) < 2^j := pow_pos two_pos j
  have h₁ := U.hessian_fourth h hb H hμ hf (.of_forall fun ξ hξ => P.piece_zero fun hn => hξ ?_)
    i k
  · have h₂ : ((2:ℝ)^j)^(9/4:ℝ) = 2^(9*j/4:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul two_pos.le]
      congr 1
      ring
    rw [h₂] at h₁
    refine ⟨h₁.2.1.trans h₁.2.2,mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left ?_ ?_)) _⟩
    · refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hj : (0:ℝ) ≤ j := j.cast_nonneg
      linarith
    · unfold remainderConstant
      positivity
  · have h₃ : (2:ℝ)^((j:ℤ)-1) = 2^j/2 := by
      rw [zpow_sub_one₀ two_ne_zero,zpow_natCast,div_eq_mul_inv]
    have h₄ : (2:ℝ)^((j:ℤ)+1) = 2*2^j := by
      rw [zpow_add_one₀ two_ne_zero,zpow_natCast,mul_comm]
    rwa [h₃,h₄] at hn

omit hb in
theorem Phase.trace_le (i k : Fin 3) (s : J) (θ : Sphere) (v : ℝ) :
    eLpNorm (fun p => frameH h.setting u i k (p,θ)) 2 (U.sectionArea h θ s v) ≤
      Inputs.hessianTrace h U := by
  unfold Inputs.hessianTrace
  refine le_iSup_of_le i ?_
  refine le_iSup_of_le k ?_
  refine le_iSup_of_le s ?_
  refine le_iSup_of_le θ ?_
  exact le_iSup (fun v => eLpNorm (fun p => frameH h.setting u i k (p,θ)) 2
    (U.sectionArea h θ s v)) v

/-- The square bound at a fixed time for any continuous real amplitude. -/
theorem Phase.amplitude_square {H : M × Sphere → ℝ} (hH : Continuous H) (s : J) {CH : ℝ≥0}
    (h₂ : ∀ θ v, eLpNorm (fun p => H (p,θ)) 2 (U.sectionArea h θ s v) ≤ CH) {k : Space → ℂ}
    (m : Moment univ k) :
    leafNorm h 2 s (phaseIntegral u (fun x => (H x : ℂ)) k) ≤
      ENNReal.ofReal (sliceConstant Cb CH) * moment k := by
  have hu := U.continuous
  have hx (p : M) : Continuous fun θ : Sphere => (p,θ) := continuous_const.prodMk continuous_id
  let ρ : M → Sphere → ℝ≥0∞ := fun p θ => ‖H (p,θ)‖ₑ
  have hρ : Measurable (Function.uncurry ρ) := hH.measurable.enorm
  have hc : Continuous (phaseIntegral u (fun x => (H x : ℂ)) k) :=
    phaseIntegral_continuous hu (Complex.continuous_ofReal.comp hH) m.first
  haveI : SFinite (h.slab.slab.slice (EuclideanSpace.basisFun (Fin 3) ℝ) s.val) := by
    haveI := (h.slab.slab.sliceVolume_properties (EuclideanSpace.basisFun (Fin 3) ℝ) s).2.2
    rw [h.slab.slab.slice_eq]
    infer_instance
  have h₁ (p : M) : ‖phaseIntegral u (fun x => (H x : ℂ)) k p‖ₑ^2 ≤ ENNReal.ofReal (4*π) *
      angularSquare univ k (fun p θ => u (p,θ)) ρ p := by
    rw [phaseIntegral_synthesis]
    refine (synthesis_square (hu.comp (hx p))
      (Complex.continuous_ofReal.comp (hH.comp (hx p))) m).trans_eq ?_
    exact congrArg _ (lintegral_congr fun θ => by
      rw [Function.comp_apply,enorm_real]
      rfl)
  have h₃ := angularSquare_le (μ := h.slab.slab.slice (EuclideanSpace.basisFun (Fin 3) ℝ) s.val)
    (E := univ) .univ m (φ := fun p θ => u (p,θ)) (ρ := ρ) hu.measurable hρ
    (C := Cb * (CH:ℝ≥0∞)^2) fun θ _ ψ hψ => U.section_levels h hb θ s (ρ := fun p => ρ p θ)
      (hρ.comp (measurable_id.prodMk measurable_const)) (fun v => by
        refine Eq.trans_le ?_ (pow_le_pow_left' (h₂ θ v) 2)
        rw [norm_square]) hψ
  rw [← (mixedNorm_inner h hc.measurable 2).2 s,eLpNorm_enorm]
  refine le_of_square ?_
  rw [norm_square,mul_pow,sliceConstant_square]
  refine (lintegral_mono h₁).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right h₃ _).trans_eq ?_
  ring

/-- **Lemma** `st:strichartz-energy-bridge:hessian-fixed-time`. The bound at every time from the
section hypothesis. -/
theorem Phase.hessian_slice {CH : ℝ≥0} (H : Inputs.hessianTrace h U ≤ CH) {f : Domain 3 → ℂ}
    (hf : Annular f) (i k : Fin 3) :
    (⨆ s : J, leafNorm h 2 s (phaseIntegral u (fun x => (frameH h.setting u i k x : ℂ))
      fun ξ => (‖ξ‖:ℂ)⁻¹ * f ξ)) ≤
        ENNReal.ofReal (2*√2*π*(Cb:ℝ)^(1/2:ℝ)*CH) * spectralNorm f := by
  obtain ⟨k₀,m,he,hN⟩ := exists_inverse hf
  refine iSup_le fun s => ?_
  have hA : phaseIntegral u (fun x => (frameH h.setting u i k x : ℂ))
      (fun ξ => (‖ξ‖:ℂ)⁻¹ * f ξ) = phaseIntegral u (fun x => (frameH h.setting u i k x : ℂ))
        (fun ξ => (‖ξ‖:ℂ)⁻¹ * k₀ ξ) :=
    phaseIntegral_congr (he.symm.mono fun ξ hξ => by simp only [hξ])
  rw [hA,← hN]
  exact U.amplitude_square h hb (U.hessian_continuous h.setting i k) s
    (fun θ v => (U.trace_le h i k s θ v).trans H) m

end Slab
end Curvature.Strichartz
