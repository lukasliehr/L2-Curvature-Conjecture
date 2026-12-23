import Curvature.Optical.Buffer.RayInput
import Curvature.Optical.CapProducts.Fixed

/-!
# Spectral data for the centre-ray estimates

Definition `st:fd136-5:cap-data`. A ray input together with an integer `j ≥ 0`, a centre and an
aperture `0 < c_* ≤ c_fixed` is also a fixed cap input on the same slab. The angular weight and the
annular datum are those of `CapDatum`. For jointly Borel amplitudes which are bounded on the cap at
every point the weighted integral over the annulus is the integral over the annular cap. It is
absolutely convergent and Borel, and it does not see the values of the amplitude off the cap.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Aggregation.Spectral (annulus angularMul)
open Angular (Space Sphere)
open Buffer Buffer.FixedData
open Initial.Differentiate (unit)
open PhaseSlab (cutWeight tau)

/-- A ray input with the frequency `Λ = 2^j`, a centre `ν` and an aperture `0 < c_* ≤ c_fixed`. The
fixed input contained in the ray input gives the record of the fixed cap estimates. -/
structure RayData (q : RayChoices) (S η : ℝ) extends RayInput q S η,
  FixedData q.toFixedChoices S η

section Symbols

variable {q : FixedChoices} {S η : ℝ} (D : FixedData q S η)

/-- The base `M = 6Hc_*`. -/
def base : ℝ := 6*q.H*D.cs

/-- The cut coefficient `f_p = ιτβ^p` with `β = b - 1`. Here `β⁰ = 1`. -/
def cutSymbol (n : ℕ) (p : ℝ × Space) (θ : Sphere) : ℝ := cutWeight D.toOpticalSlab q.ι 0 n p θ

/-- The size `e_p = ηκ₀^p` of `f_p`. -/
def cutSize (_ : FixedData q S η) (n : ℕ) : ℝ := η*(1/64)^n

theorem base_pos : 0 < base D := by
  have h1 := FixedInput.H_pos q
  have h2 := D.cs_mem.1
  unfold base
  positivity

theorem cutSize_pos (n : ℕ) : 0 < cutSize D n := mul_pos D.η_mem.1 (by positivity)

theorem cutSymbol_eq (n : ℕ) (p : ℝ × Space) (θ : Sphere) :
    cutSymbol D n p θ = q.ι p.2 * tau D.phase p θ * (D.b p θ - 1)^n := by
  rw [cutSymbol,cutWeight,Real.rpow_zero,mul_one]

theorem cutSymbol_zero (p : ℝ × Space) (θ : Sphere) :
    cutSymbol D 0 p θ = q.ι p.2 * tau D.phase p θ := by rw [cutSymbol_eq,pow_zero,mul_one]

/-- The products `b^a f_p` are the cut weights. -/
theorem cutSymbol_power (a : ℝ) (n : ℕ) (p : ℝ × Space) (θ : Sphere) :
    D.b p θ ^ a * cutSymbol D n p θ = cutWeight D.toOpticalSlab q.ι a n p θ := by
  rw [cutSymbol_eq,cutWeight]
  change _ = q.ι p.2 * D.b p θ ^ a * tau D.phase p θ * (D.b p θ - 1)^n
  ring

end Symbols

namespace CapDatum

variable {q : FixedChoices} {S η : ℝ} {D : FixedData q S η} (E : CapDatum D)

/-- The numbers `D_k = M^k(1+k)γ`. -/
def level (k : ℕ) : ℝ := base D^k * (1+k) * E.γ

theorem level_nonneg (k : ℕ) : 0 ≤ E.level k := by
  have h1 := (base_pos D).le
  have h2 := E.γ_nonneg
  unfold level
  positivity

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : ℝ × Space → Sphere → V}

/-- The amplitude can be extended by zero off the cap. -/
theorem op_extend (p : ℝ × Space) : E.op V (fun p => D.cap.indicator (G p)) p = E.op V G p := by
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  by_cases h : unit ξ ∈ D.cap
  · simp only [density,indicator_of_mem h]
  · simp only [density,angularMul,E.off _ h,Complex.ofReal_zero,zero_mul,mul_zero,zero_smul]

/-- The weighted integral over the annulus is the integral over the annular cap. -/
theorem op_sector (p : ℝ × Space) : E.op V G p = ∫ ξ in D.sector, E.density G p ξ := by
  have hm : MeasurableSet (annulus (2^D.j)) :=
    (Aggregation.Spectral.annulus_support (by positivity)).compact.measurableSet
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm
    (fun ξ hξ => (D.mem_sector.mp hξ).1) fun ξ hξ => ?_
  rw [density,E.weighted_datum.off ξ hξ.2,mul_zero,zero_smul]

variable [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V]

/-- The weighted integrals are Borel functions on the slab. -/
theorem op_borel (hG : D.Amplitude G) : Measurable fun p : ↥(region S) => E.op V G p := by
  letI := FiniteDimensional.complete ℂ V
  have h1 : (fun p : ↥(region S) => E.op V G p) = fun p : ↥(region S) => D.op G E.class' p :=
    funext fun p => (E.op_class hG p.2).2
  rw [h1]
  exact op_measurable D hG E.class'

/-- Definition `st:fd136-5:cap-data`. The datum `η_ν h` is supported on the annular cap with
`‖η_ν h‖₂² ≤ ∫ η_ν|h|² dξ = γ²`. For amplitudes in a fixed fibre the weighted integral is pointwise
absolutely convergent and Borel, and it equals the unweighted integral over the annular cap. -/
theorem cap_data (hG : D.Amplitude G) :
    Aggregation.Spectral.Datum D.sector (angularMul E.χ E.h) ∧
    eLpNorm (angularMul E.χ E.h) 2 volume ≤ ENNReal.ofReal E.γ ∧
    (∀ p ∈ region S, IntegrableOn (E.density G p) (annulus (2^D.j)) ∧
      E.op V G p = D.op G E.class' p) ∧
    Measurable fun p : ↥(region S) => E.op V G p :=
  letI := FiniteDimensional.complete ℂ V
  ⟨E.weighted_datum,E.weighted_norm,fun _ hp => E.op_class hG hp,E.op_borel hG⟩

end CapDatum

end Curvature.Optical.CapProducts
