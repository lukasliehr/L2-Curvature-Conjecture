import Curvature.Aggregation.AssembledError.LapseBorel
import Curvature.Aggregation.AssembledError.Powers
import Curvature.Aggregation.TensorCoarea.Phase

/-!
# Angular coarea with powers of the null lapse, the argument

For `st:active-error:assembled:coarea`. The argument uses four properties of an amplitude, namely
the measurability of its length and of the output, the absolute convergence of the frequency
integral and the angular Cauchy--Schwarz inequality. They hold for sections of a complex vector
bundle over the slab and for amplitudes with values in a fixed fibre. The datum `h` is in `L¹` with
`λh` in `L²`. The bound with the constant `2π√(2B)` contains no lower bound for the null lapse. It
is applied to the amplitudes `b⁻¹β^m a` to start the recursion for the powers of the null lapse.
-/

open Filter Set Module Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal Real
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.AssembledError

open Angular (Space Sphere σ)
open Spectral (integrand synthesis synthesis_congr)
open TensorCoarea
open LevelSlab (Slab length length_eq BorelLength)

section Datum

variable {h : Space → ℂ}

/-- A datum in `L¹` with `λh` in `L²` has a Borel representative with the same norm `‖λh‖`. -/
theorem exists_moment (h₁ : Integrable h volume)
    (h₂ : MemLp (fun ξ : Space => ‖ξ‖ • h ξ) 2 volume) :
    ∃ g, Moment univ g ∧ h =ᵐ[volume] g ∧ moment g = moment h := by
  have he : h =ᵐ[volume] h₁.1.mk h := h₁.1.ae_eq_mk
  have he' : (fun ξ : Space => ‖ξ‖ • h ξ) =ᵐ[volume] fun ξ => ‖ξ‖ • h₁.1.mk h ξ :=
    he.mono fun ξ hξ => congrArg (‖ξ‖ • ·) hξ
  exact ⟨h₁.1.mk h,⟨h₁.1.stronglyMeasurable_mk.measurable,fun ξ _ h => (h (mem_univ _)).elim,
    h₁.congr he,h₂.ae_eq he'⟩,he,(eLpNorm_congr_ae he').symm⟩

theorem integrand_class {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (φ : Sphere → ℝ)
    (a : Sphere → V) {g : Space → ℂ} (he : h =ᵐ[volume] g) :
    integrand φ a h =ᵐ[volume] integrand φ a g :=
  he.mono fun ξ hξ => by simp only [integrand,hξ]

/-- The constant `2π√(2B)`. -/
theorem coarea_constant (B : ℝ) : (σ univ * ENNReal.ofReal (2*π) * ENNReal.ofReal B)^(1/2:ℝ) =
    ENNReal.ofReal (2*π*√(2*B)) := by
  rcases le_total 0 B with hB | hB
  · have hπ := Real.pi_pos
    rw [Angular.sphere_mass_ennreal,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_rpow_of_nonneg (by positivity)
        (by norm_num),← Real.sqrt_eq_rpow,show 4*π*(2*π)*B = (2*π)^2*(2*B) by ring,
      Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  · rw [ENNReal.ofReal_of_nonpos hB,mul_zero,ENNReal.zero_rpow_of_pos (by norm_num),
      Real.sqrt_eq_zero_of_nonpos (by linarith),mul_zero,ENNReal.ofReal_zero]

end Datum

variable {K : Set ℝ} {X M : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [TopologicalSpace M] [ChartedSpace X M] (D : LevelSlab K X M)
    [MeasurableSpace M]

section FaceNorm

variable [IsManifold 𝓘(ℝ,X) ∞ M] [BorelSpace M] [SecondCountableTopology M] {E : Set Sphere}
    {ρ ρ' : ℝ × M → Sphere → ℝ≥0∞}

/-- The own norm is monotone and homogeneous in the length of the amplitude on the slab. -/
theorem faceNorm_le_mul {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ t ∈ K, ∀ x θ, ρ' (t,x) θ ≤ c * ρ (t,x) θ) :
    D.faceNorm E ρ' ≤ c * D.faceNorm E ρ := by
  refine iSup_le fun v => iSup₂_le fun θ hθ => ?_
  have h₁ : ∫⁻ t in K, ∫⁻ x, ρ' (t,x) θ^2 ∂D.area t v θ ≤
      c^2 * ∫⁻ t in K, ∫⁻ x, ρ (t,x) θ^2 ∂D.area t v θ := by
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc)]
    refine setLIntegral_mono' D.time fun t ht => ?_
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc)]
    refine lintegral_mono fun x => ?_
    rw [← mul_pow]
    exact pow_le_pow_left' (h t ht x θ) 2
  refine (ENNReal.rpow_le_rpow h₁ (by norm_num)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
    show ((2:ℕ):ℝ) * (1/2) = 1 by norm_num,ENNReal.rpow_one]
  refine mul_le_mul_right (le_iSup_of_le v ?_) c
  exact le_iSup₂ (f := fun θ (_ : θ ∈ E) =>
    (∫⁻ t in K, ∫⁻ x, ρ (t,x) θ^2 ∂D.area t v θ)^(1/2:ℝ)) θ hθ

end FaceNorm

variable {V : Slab K M → Type*} [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
    {a : ∀ p : Slab K M, Sphere → V p} {h : Space → ℂ}

/-- The properties of an amplitude on the slab which enter the coarea argument. -/
structure CoareaAmplitude (a : ∀ p : Slab K M, Sphere → V p) : Prop where
  borel : BorelLength K univ (length a)
  integrable : ∀ g, Moment univ g → ∀ p : Slab K M,
    Integrable (integrand (D.phase p) (a p) g) volume
  square : ∀ g, Moment univ g → ∀ p : Slab K M,
    ‖synthesis (D.phase p) (a p) g‖ₑ^2 ≤ σ univ * D.square univ g (length a) p
  output : ∀ g, Moment univ g → Measurable fun p : Slab K M => ‖synthesis (D.phase p) (a p) g‖

variable [IsManifold 𝓘(ℝ,X) ∞ M] [BorelSpace M] [SecondCountableTopology M] [MeasurableSpace X]
    [BorelSpace X] {D}

namespace CoareaAmplitude

variable (ha : CoareaAmplitude D a) (h₁ : Integrable h volume)
    (h₂ : MemLp (fun ξ : Space => ‖ξ‖ • h ξ) 2 volume)
include ha h₁ h₂

omit [IsManifold 𝓘(ℝ,X) ∞ M] [BorelSpace M] [SecondCountableTopology M] [MeasurableSpace X]
  [BorelSpace X] in
/-- The frequency integral converges absolutely at every point of the slab. -/
theorem absolute (p : Slab K M) : Integrable (integrand (D.phase p) (a p) h) volume := by
  obtain ⟨g,d,he,-⟩ := exists_moment h₁ h₂
  exact (ha.integrable g d p).congr (integrand_class _ _ he).symm

omit [IsManifold 𝓘(ℝ,X) ∞ M] [BorelSpace M] [SecondCountableTopology M] [MeasurableSpace X]
  [BorelSpace X] in
theorem norm_measurable : Measurable fun p : Slab K M => ‖synthesis (D.phase p) (a p) h‖ := by
  obtain ⟨g,d,he,-⟩ := exists_moment h₁ h₂
  simp only [synthesis_congr _ _ he]
  exact ha.output g d

/-- The bound with the constant `2π√(2B)`. -/
theorem bound {B : ℝ} (hB : ∀ t ∈ K, ∀ x θ, D.b (t,x) θ ≤ B) :
    eLpNorm (fun p : Slab K M => ‖synthesis (D.phase p) (a p) h‖) 2 D.flat ≤
      ENNReal.ofReal (2*π*√(2*B)) * D.faceNorm univ (length a) * moment h := by
  obtain ⟨g,d,he,hm⟩ := exists_moment h₁ h₂
  simp only [synthesis_congr _ _ he]
  rw [← hm,← coarea_constant]
  refine norm_of_squares (r := ∫⁻ p : Slab K M, D.square univ g (length a) p ∂D.flat) ?_
    (D.flat_row .univ d ha.borel fun t ht x θ _ => hB t ht x θ)
  rw [LevelSlab.norm_square]
  simp only [enorm_norm]
  exact integrate_square (ha.square g d)

end CoareaAmplitude

/-- The powers of the null lapse for an amplitude with a finite own norm. The own norm does not
enter the bound. -/
theorem coarea_powers
    (ha : ∀ l m, CoareaAmplitude D (lapsePower (fun (p : Slab K M) θ => D.b p θ) l m a))
    (h₁ : Integrable h volume) (h₂ : MemLp (fun ξ : Space => ‖ξ‖ • h ξ) 2 volume) {κ H : ℝ}
    (hκ : κ ∈ Ioo (0:ℝ) 1) (hβ : ∀ t ∈ K, ∀ x θ, |D.b (t,x) θ - 1| ≤ κ)
    (hf : D.faceNorm univ (length a) ≠ ⊤) (hH : 0 ≤ H)
    (h₀ : ∀ m, powerNorm D.flat (fun p : Slab K M => D.phase p) (fun p θ => D.b p θ) a h 0 m ≤
      ENNReal.ofReal (H * κ ^ m)) (m : ℕ) {l : ℤ} (hl : l ∈ ({-1,0,1} : Set ℤ)) :
    powerNorm D.flat (fun p : Slab K M => D.phase p) (fun p θ => D.b p θ) a h l m ≤
      ENNReal.ofReal ((1-κ)⁻¹ * (H * κ ^ m)) := by
  have hb (p : Slab K M) (θ : Sphere) : D.b p θ ≠ 0 := (D.b_pos p.2.1 p.1.2 θ).ne'
  let C := ENNReal.ofReal (2*π*√(2*(1+κ))) *
    (ENNReal.ofReal ((1-κ)⁻¹) * D.faceNorm univ (length a)) * moment h
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)) h₂.2.ne
  refine lapse_powers hκ hb (fun l m p => (ha l m).absolute h₁ h₂ p)
    (fun l m => ((ha l m).norm_measurable h₁ h₂).aestronglyMeasurable) hC (fun m => ?_) hH h₀ m hl
  refine ((ha (-1) m).bound h₁ h₂ (B := 1+κ) fun t ht x θ => by
    linarith [(abs_le.mp (hβ t ht x θ)).2]).trans ?_
  have h₃ : D.faceNorm univ (length (lapsePower (fun (p : Slab K M) θ => D.b p θ) (-1) m a)) ≤
      ENNReal.ofReal ((1-κ)⁻¹) * ENNReal.ofReal (κ ^ m) * D.faceNorm univ (length a) := by
    refine faceNorm_le_mul D (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      fun t ht x θ => ?_
    have h₄ := length_eq (lapsePower (fun (p : Slab K M) θ => D.b p θ) (-1) m a)
      (LevelSlab.point ht x) θ
    have h₅ := length_eq a (LevelSlab.point ht x) θ
    change length _ (t,x) θ = _ at h₄
    change length a (t,x) θ = _ at h₅
    rw [h₄,h₅,lapsePower_enorm]
    exact mul_le_mul_left (inverse_power_le hκ.2 (hβ t ht x θ) m) _
  calc _ ≤ ENNReal.ofReal (2*π*√(2*(1+κ))) *
        (ENNReal.ofReal ((1-κ)⁻¹) * ENNReal.ofReal (κ ^ m) * D.faceNorm univ (length a)) *
          moment h := by gcongr
    _ = C * ENNReal.ofReal (κ ^ m) := by ring

end Curvature.Aggregation.AssembledError
