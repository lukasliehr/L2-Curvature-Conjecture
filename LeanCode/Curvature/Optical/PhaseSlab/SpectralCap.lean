import Curvature.AngularCutoff.Sector
import Curvature.Measure.Coarea.Polar
import Curvature.Measure.Representative

/-!
# Cap data and cap operators

Definition `st:angular:cap-def`, the part without a slab. For `Λ ≥ 1`, `0 < c ≤ 1/2` and a centre ν
the spectral set consists of the vectors `λω` with `Λ/2 ≤ λ ≤ 2Λ` and `ω` in the closed cap of chord
radius `δ = cΛ^{-1/2}`. It is compact and has the volume `πδ²((2Λ)³-(Λ/2)³)/3`. Cap data are the
square integrable classes which vanish off this set. The integral with a phase and an amplitude in
the angle is absolutely convergent and does not depend on the representative.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Optical.PhaseSlab

open Angular (Space Sphere σ)
open Coarea.Polar (radial weight)

/-- The frequency, the aperture and the centre of a spectral cap. -/
structure SpectralCap where
  Λ : ℝ
  c : ℝ
  ν : Sphere
  one_le : 1 ≤ Λ
  pos : 0 < c
  le_half : c ≤ 1/2

namespace SpectralCap

variable (K : SpectralCap)

/-- The chord radius `δ = c_*Λ^{-1/2}`. -/
def δ : ℝ := K.c * K.Λ ^ (-(1:ℝ)/2)

/-- The closed cap `Ω = {ω : |ω - ν| ≤ δ}`. -/
def cap : Set Sphere := AngularCutoff.Sector.cap K.ν K.δ

/-- The spectral set `{λω : Λ/2 ≤ λ ≤ 2Λ, ω ∈ Ω}`. -/
def spectrum : Set Space :=
  (fun z : ℝ × Sphere => z.1 • (z.2 : Space)) '' (Icc (K.Λ/2) (2*K.Λ) ×ˢ K.cap)

/-- The volume of the spectral set. -/
def mass : ℝ := π*K.δ^2/3*((2*K.Λ)^3 - (K.Λ/2)^3)

theorem Λ_pos : 0 < K.Λ := zero_lt_one.trans_le K.one_le

theorem δ_mem : K.δ ∈ Ioc (0:ℝ) (1/2) := by
  refine ⟨mul_pos K.pos (Real.rpow_pos_of_pos K.Λ_pos _),?_⟩
  refine (mul_le_of_le_one_right K.pos.le ?_).trans K.le_half
  exact Real.rpow_le_one_of_one_le_of_nonpos K.one_le (by norm_num)

theorem cap_eq : K.cap = closedBall K.ν K.δ := AngularCutoff.Sector.cap_eq _ _

theorem cap_compact : IsCompact K.cap := K.cap_eq ▸ isCompact_closedBall _ _

theorem cap_measurable : MeasurableSet K.cap := K.cap_compact.isClosed.measurableSet

theorem center_mem : K.ν ∈ K.cap := K.cap_eq ▸ mem_closedBall_self K.δ_mem.1.le

theorem cap_area : σ K.cap = ENNReal.ofReal (π*K.δ^2) := by
  rw [cap_eq,AngularCutoff.Arcs.cap_area _ K.δ_mem.1.le,min_eq_left]
  have := K.δ_mem.1
  have := K.δ_mem.2
  nlinarith

theorem spectrum_compact : IsCompact K.spectrum := (isCompact_Icc.prod K.cap_compact).image
  (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))

theorem spectrum_measurable : MeasurableSet K.spectrum := K.spectrum_compact.isClosed.measurableSet

/-- A point on a ray lies in the spectral set if its length and its direction do. -/
theorem ray_mem {r : ℝ} (hr : 0 < r) (ω : Sphere) :
    r • (ω : Space) ∈ K.spectrum ↔ r ∈ Icc (K.Λ/2) (2*K.Λ) ∧ ω ∈ K.cap := by
  refine ⟨fun h => ?_,fun h => ⟨(r,ω),h,rfl⟩⟩
  obtain ⟨⟨s,ν⟩,⟨hs,hν⟩,he⟩ := h
  have hs0 : 0 < s := (half_pos K.Λ_pos).trans_le hs.1
  have h1 : s = r := by
    have := congrArg norm he
    simpa [norm_smul,abs_of_pos hr,abs_of_pos hs0] using this
  subst h1
  have h2 : ν = ω := Subtype.ext (smul_right_injective _ hr.ne' he)
  exact ⟨hs,h2 ▸ hν⟩

/-- The spectral volume is `πδ²((2Λ)³-(Λ/2)³)/3`. -/
theorem volume_spectrum : volume K.spectrum = ENNReal.ofReal K.mass := by
  have hΛ := K.Λ_pos
  have hi : (∫⁻ r in Icc (K.Λ/2) (2*K.Λ), ENNReal.ofReal (r^2)) =
      ENNReal.ofReal (((2*K.Λ)^3 - (K.Λ/2)^3)/3) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((continuous_pow 2).continuousOn.integrableOn_Icc) (.of_forall fun r => sq_nonneg r),
      integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith),integral_pow]
    norm_num
  rw [← lintegral_indicator_one K.spectrum_measurable,
    (Coarea.Polar.polar_nonneg (measurable_one.indicator K.spectrum_measurable)).2.1]
  have h1 (ω : Sphere) : (∫⁻ r, weight (K.spectrum.indicator 1) (r,ω) ∂radial) =
      K.cap.indicator (fun _ => ENNReal.ofReal (((2*K.Λ)^3 - (K.Λ/2)^3)/3)) ω := by
    have h2 : (∫⁻ r, weight (K.spectrum.indicator 1) (r,ω) ∂radial) =
        ∫⁻ r in Ioi (0:ℝ), (Icc (K.Λ/2) (2*K.Λ)).indicator
          (fun r => K.cap.indicator (fun _ => ENNReal.ofReal (r^2)) ω) r := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      change ENNReal.ofReal (r^2) * K.spectrum.indicator 1 (r • (ω : Space)) = _
      by_cases h3 : r ∈ Icc (K.Λ/2) (2*K.Λ) <;> by_cases h4 : ω ∈ K.cap <;>
        simp [indicator,K.ray_mem hr,h3,h4]
    have hs : Icc (K.Λ/2) (2*K.Λ) ⊆ Ioi 0 := fun r hr => (half_pos hΛ).trans_le hr.1
    rw [h2,setLIntegral_indicator measurableSet_Icc,inter_eq_self_of_subset_left hs]
    by_cases h4 : ω ∈ K.cap
    · simp only [indicator_of_mem h4]
      exact hi
    · simp [indicator_of_notMem h4]
  simp only [h1]
  have hc : 0 ≤ ((2*K.Λ)^3 - (K.Λ/2)^3)/3 := by
    have := pow_le_pow_left₀ (half_pos hΛ).le (show K.Λ/2 ≤ 2*K.Λ by linarith) 3
    linarith
  rw [lintegral_indicator K.cap_measurable,setLIntegral_const,cap_area,← ENNReal.ofReal_mul hc]
  congr 1
  rw [mass]
  ring

theorem mass_pos : 0 < K.mass := by
  have hΛ := K.Λ_pos
  have h1 : (K.Λ/2)^3 < (2*K.Λ)^3 :=
    pow_lt_pow_left₀ (by linarith) (half_pos hΛ).le (by norm_num)
  have h2 := K.δ_mem.1
  have := Real.pi_pos
  exact mul_pos (by positivity) (sub_pos.mpr h1)

end SpectralCap
end Curvature.Optical.PhaseSlab
