import Curvature.Aggregation.CapInputs.ScalarData

/-!
# A cap as a frequency integral of a raw integrable array

For Lemma `st:fd144-1:separate`. At a fixed point of the slab the cap `A_σ^k[Y;v_i]` is the integral
over the frequency `ξ = λω` of `e^{iλu_ω} η_σ(ω) (λ/Λ)^{-i} v(ξ) Y_ω ⊗ w_ω^{⊗k}` whenever the raw
length `η_σ(ω) |v(ξ)| |Y_ω|` has a finite integral. No bound of the array in the angle is needed.
The normalized radial multiplier is at most four, and the increments are at most `K c_*` on the cap.
-/

open Filter Set MeasureTheory Metric
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Aggregation.CapTransfer

open Angular (Space Sphere σ)
open CapInputs
open Initial.Differentiate (unit unit_measurable)
open Optical.NormalData (Event)
open TransportCap (SliceFrame power power_norm)

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : PairConstants} (P : ScalarPair κ G) (m : Fin 2)
    {W : Type*} [NormedAddCommGroup W]

/-- The raw length `η_σ(ω) |v(ξ)| |Y_ω|` at `ξ = λω`. -/
def rawLength (Y : Event → Sphere → W) (q : Event) (ξ : Space) : ℝ≥0∞ :=
  ‖P.η m (unit ξ)‖ₑ * ‖P.spectral.v ξ‖ₑ * ‖Y q (unit ξ)‖ₑ

variable [NormedSpace ℂ W] (e : SliceFrame G.slab) (i : ℤ) (k : ℕ)

/-- The density `e^{iλu_ω} (λ/Λ)^{-i} v(ξ) η_σ(ω) Y_ω ⊗ w_ω^{⊗k}` in the frequency. -/
def capDensity (Y : Event → Sphere → W) (q : Event) :
    Space → PiLp 2 fun _ : Fin k → Fin 3 => W :=
  Spectral.integrand (fun θ => G.phase.phase θ q)
    (Point.amplitude ((P.cap m).capData.operator e) k Y q) ((P.cap m).datum.h (-i))

variable {P m e i k} {Y : Event → Sphere → W} {q : Event}

theorem amplitude_raw (hq : q.1 ∈ Icc 0 S) (θ : Sphere) :
    ‖Point.amplitude ((P.cap m).capData.operator e) k Y q θ‖ₑ ≤
      ENNReal.ofReal ((κ.single.K * P.spectral.c) ^ k) * (‖P.η m θ‖ₑ * ‖Y q θ‖ₑ) := by
  have hK : 0 ≤ κ.single.K * P.spectral.c :=
    mul_nonneg (zero_le_one.trans κ.single.one_le_K) P.spectral.c_pos.le
  have h : ‖Point.amplitude ((P.cap m).capData.operator e) k Y q θ‖ ≤
      (κ.single.K * P.spectral.c) ^ k * (‖P.η m θ‖ * ‖Y q θ‖) := by
    rw [Point.amplitude,norm_smul,power_norm,Complex.norm_real]
    change ‖P.η m θ‖ * _ ≤ _
    by_cases hθ : θ ∈ P.B m
    · have hw : ‖((P.cap m).capData.operator e).w q θ‖ ≤ κ.single.K * P.spectral.c :=
        ((P.cap m).capData.operator e).bound_w q ⟨hq,mem_univ _⟩ θ hθ
      calc _ ≤ ‖P.η m θ‖ * ((κ.single.K * P.spectral.c) ^ k * ‖Y q θ‖) := by
            gcongr
        _ = _ := by ring
    · have h₀ : P.η m θ = 0 := (P.cap m).off_cap θ hθ
      rw [h₀]
      simp
  rw [← ofReal_norm,← ofReal_norm (P.η m θ),← ofReal_norm (Y q θ),
    ← ENNReal.ofReal_mul (norm_nonneg _),← ENNReal.ofReal_mul (pow_nonneg hK k)]
  exact ENNReal.ofReal_le_ofReal h

/-- The density of a cap is bounded by the raw length. -/
theorem density_raw (hi : i ∈ Icc (0:ℤ) 2) (hq : q.1 ∈ Icc 0 S) (ξ : Space) :
    ‖capDensity P m e i k Y q ξ‖ₑ ≤
      ENNReal.ofReal (4 * (κ.single.K * P.spectral.c) ^ k) * rawLength P m Y q ξ := by
  have h₁ := Spectral.integrand_norm (fun θ => G.phase.phase θ q)
    (Point.amplitude ((P.cap m).capData.operator e) k Y q) ((P.cap m).datum.h (-i)) ξ
  have h₂ : ‖(P.cap m).datum.h (-i) ξ‖ ≤ 4 * ‖P.spectral.v ξ‖ :=
    (P.cap m).multiplier_le ⟨by have := hi.2; omega,by have := hi.1; omega⟩ ξ
  have h₃ : ‖capDensity P m e i k Y q ξ‖ₑ ≤
      ‖Point.amplitude ((P.cap m).capData.operator e) k Y q (unit ξ)‖ₑ *
        (4 * ‖P.spectral.v ξ‖ₑ) := by
    rw [← ofReal_norm,← ofReal_norm,← ofReal_norm (P.spectral.v ξ),
      ← ENNReal.ofReal_ofNat 4,← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (h₁.trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)))
  refine h₃.trans ((mul_le_mul' (amplitude_raw hq _) le_rfl).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,rawLength]
  ring

/-- The density of a cap vanishes at the origin and off the angles of the closed cap. -/
theorem density_off {ξ : Space} (hξ : ξ = 0 ∨ unit ξ ∉ P.B m) : capDensity P m e i k Y q ξ = 0 := by
  rcases hξ with rfl | hξ
  · exact Spectral.integrand_origin _ _ _
  · have h₀ : P.η m (unit ξ) = 0 := (P.cap m).off_cap _ hξ
    rw [← norm_le_zero_iff]
    refine (Spectral.integrand_norm _ _ _ ξ).trans_eq ?_
    have h₁ : Point.amplitude ((P.cap m).capData.operator e) k Y q (unit ξ) = 0 := by
      rw [Point.amplitude]
      change ((P.η m (unit ξ) : ℝ) : ℂ) • _ = _
      rw [h₀,Complex.ofReal_zero,zero_smul]
    rw [h₁,norm_zero,zero_mul]

omit [NormedAddCommGroup W] [NormedSpace ℂ W] in
/-- The weight of one frequency vanishes at the origin and off the angles of the closed cap. -/
theorem weight_zero (P : ScalarPair κ G) (m : Fin 2) {ξ : Space} (hξ : ξ = 0 ∨ unit ξ ∉ P.B m) :
    (P.η m (unit ξ) : ℂ) * P.spectral.v ξ = 0 := by
  rcases hξ with rfl | hξ
  · have h₀ : P.spectral.v 0 = 0 := by
      refine P.spectral.annular 0 fun h => ?_
      rw [norm_zero] at h
      have h₁ : (0:ℝ) < 2 ^ P.spectral.j := pow_pos two_pos _
      linarith [h.1]
    rw [h₀,mul_zero]
  · have h₀ : P.η m (unit ξ) = 0 := (P.cap m).off_cap _ hξ
    rw [h₀,Complex.ofReal_zero,zero_mul]

variable [FiniteDimensional ℂ W] [MeasurableSpace W] [BorelSpace W]
    (hY : Measurable (((Icc 0 S ×ˢ univ) ×ˢ P.B m).restrict (Function.uncurry Y)))
    (hq : q.1 ∈ Icc 0 S)
include hY hq

theorem density_borel : StronglyMeasurable (capDensity P m e i k Y q) :=
  Spectral.integrand_measurable
    (Point.phase_borel ((P.cap m).capData.operator e) ⟨hq,mem_univ _⟩)
    (Point.amplitude_borel ((P.cap m).capData.operator e) ⟨hq,mem_univ _⟩ hY)
    (TransportCap.Datum.h_borel _ _)

omit [NormedSpace ℂ W] [FiniteDimensional ℂ W] in
theorem raw_borel : Measurable (rawLength P m Y q) := by
  have h₁ : Measurable ((P.B m).restrict (Y q)) :=
    TransportCap.measurable_section hY ⟨hq,mem_univ _⟩
  have h₂ := TransportCap.extend_measurable (P.cap m).cap_measurable h₁
  have h₃ : rawLength P m Y q = fun ξ => ‖P.η m (unit ξ)‖ₑ * ‖P.spectral.v ξ‖ₑ *
      ‖(P.B m).indicator (Y q) (unit ξ)‖ₑ := by
    funext ξ
    by_cases hθ : unit ξ ∈ P.B m
    · rw [indicator_of_mem hθ,rawLength]
    · have h₀ : P.η m (unit ξ) = 0 := (P.cap m).off_cap _ hθ
      rw [rawLength,h₀]
      simp
  rw [h₃]
  exact (((P.cap m).borel_η.comp unit_measurable).enorm.mul P.spectral.borel.enorm).mul
    (h₂.comp unit_measurable).enorm

/-- The cap at a point where the raw length has a finite integral is the integral of its density
over the frequency. -/
theorem cap_integral (hi : i ∈ Icc (0:ℤ) 2) (h : ∫⁻ ξ, rawLength P m Y q ξ ≠ ⊤) :
    P.A m e i k Y q = ∫ ξ, capDensity P m e i k Y q ξ := by
  letI := FiniteDimensional.proper_rclike ℂ W
  haveI : CompleteSpace (PiLp 2 fun _ : Fin k → Fin 3 => W) := FiniteDimensional.complete ℂ _
  have hb := density_borel (e := e) (i := i) (k := k) hY hq
  have ha : -i ∈ Icc (-2:ℤ) 1 := ⟨by have := hi.2; omega,by have := hi.1; omega⟩
  have hint : Integrable (capDensity P m e i k Y q) := by
    refine ⟨hb.aestronglyMeasurable,(lintegral_mono fun ξ => density_raw hi hq ξ).trans_lt ?_⟩
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr h)
  have h₁ : P.A m e i k Y q = ∫ θ, Spectral.F ((P.cap m).datum.h (-i)) (G.phase.phase θ q) θ •
      Point.amplitude ((P.cap m).capData.operator e) k Y q θ ∂σ := by
    change ((P.cap m).capData.operator e).signed (-i) k Y q = _
    rw [TransportCap.Operator.signed]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ => ?_).trans
      (integral_congr_ae (.of_forall fun θ => ?_))
    · rw [TransportCap.Operator.integrand,TransportCap.Datum.η_off hθ,Complex.ofReal_zero,
        zero_mul,zero_smul]
    · change ((((P.cap m).capData.operator e).η θ : ℂ) *
        (P.cap m).datum.F (-i) θ (G.phase.phase θ q)) • _ = _
      rw [radial_eq,mul_comm,mul_smul]
      rfl
  rw [h₁,Spectral.integral_rays hb hint]
  refine integral_congr_ae ?_
  filter_upwards [(P.cap m).datum.good_ae ha] with θ hθ
  exact (Spectral.ray_transform (V := PiLp 2 fun _ : Fin k → Fin 3 => W)
    (fun θ => G.phase.phase θ q) (Point.amplitude ((P.cap m).capData.operator e) k Y q)
      ((good_iff _ _ θ).mp hθ)).symm

end Curvature.Aggregation.CapTransfer
