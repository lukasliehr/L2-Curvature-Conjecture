import Curvature.Aggregation.CapOperators
import Curvature.Optical.CapProducts.TensorPowers

/-!
# Weighted spectral data on a fixed cap

For Theorem `st:a19-cap-products:fixed` and Definition `st:fd136-5:cap-data`. An angular weight
`η_ν` with values in `[0,1]` which is zero off the closed cap turns an annular datum h into the
unweighted datum `η_ν h` of the cap, with norm at most `γ_ν(h) = ‖η_ν^{1/2}h‖₂`. The weighted
integrals over the annulus are the integrals of this datum. A bounded Borel multiplier on the
annular cap, extended by zero off it, costs its bound, and the multiplier `λ/Λ` on the annulus costs
a factor two.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Aggregation.Spectral (annulus annulus_support Datum angularMul)
open Angular (Space Sphere)
open Buffer Buffer.FixedData
open Initial.Differentiate (unit unit_measurable)

variable {q : FixedChoices} {S η : ℝ}

/-- An angular weight `η_ν : 𝕊² → [0,1]`, which is Borel and zero off the closed cap, and an annular
datum h, a Borel function in `L²(dξ)` which is zero off `𝒜_Λ`. -/
structure CapDatum (D : FixedData q S η) where
  χ : Sphere → ℝ
  h : Space → ℂ
  borel : Measurable χ
  mem : ∀ θ, χ θ ∈ Icc (0:ℝ) 1
  off : ∀ θ ∉ D.cap, χ θ = 0
  datum : Datum (annulus (2^D.j)) h

namespace CapDatum

variable {D : FixedData q S η} (E : CapDatum D)

/-- The mass `γ_ν(h) = ‖η_ν^{1/2}h‖₂`. -/
def γ : ℝ := (eLpNorm (angularMul (fun θ => √(E.χ θ)) E.h) 2 volume).toReal

theorem γ_nonneg : 0 ≤ E.γ := ENNReal.toReal_nonneg

theorem root_datum : Datum (annulus (2^D.j)) (angularMul (fun θ => √(E.χ θ)) E.h) :=
  (E.datum.angularMul (C := 1) (Real.continuous_sqrt.measurable.comp E.borel) fun θ => by
    rw [Function.comp_apply,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (E.mem θ).2).1

theorem ofReal_γ : ENNReal.ofReal E.γ = eLpNorm (angularMul (fun θ => √(E.χ θ)) E.h) 2 volume :=
  ENNReal.ofReal_toReal E.root_datum.square.2.ne

/-- The weighted datum `η_ν h` is supported in the annular cap. -/
theorem weighted_datum : Datum D.sector (angularMul E.χ E.h) := by
  have h1 := (E.datum.angularMul (C := 1) E.borel fun θ => by
    rw [abs_of_nonneg (E.mem θ).1]
    exact (E.mem θ).2).1
  refine ⟨h1.borel,fun ξ hξ => ?_,h1.square⟩
  by_cases h2 : ξ ∈ annulus (2^D.j)
  · have h3 : unit ξ ∉ D.cap := fun h => hξ (D.mem_sector.mpr ⟨h2,h⟩)
    rw [angularMul,E.off _ h3,Complex.ofReal_zero,zero_mul]
  · exact h1.off ξ h2

/-- `‖η_ν h‖₂ ≤ γ_ν(h)`, since `η_ν² ≤ η_ν`. -/
theorem weighted_norm : eLpNorm (angularMul E.χ E.h) 2 volume ≤ ENNReal.ofReal E.γ := by
  rw [E.ofReal_γ]
  refine eLpNorm_mono fun ξ => ?_
  have h1 := E.mem (unit ξ)
  rw [angularMul,angularMul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg h1.1,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (by nlinarith [h1.1,h1.2]))
    (norm_nonneg _)

/-- The class of the weighted datum. -/
theorem exists_class : ∃ g : D.Data, D.spectral.Represents g (angularMul E.χ E.h) ∧
    ‖g‖ ≤ E.γ := by
  obtain ⟨g,hg,hn⟩ := E.weighted_datum.cap_class
  refine ⟨g,hg,?_⟩
  have h1 := hn.trans_le E.weighted_norm
  rw [← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_ofReal_iff E.γ_nonneg).mp h1

/-- The unweighted datum `η_ν h` of the cap. -/
def class' : D.Data := E.exists_class.choose

theorem class_represents : D.spectral.Represents E.class' (angularMul E.χ E.h) :=
  E.exists_class.choose_spec.1

theorem class_norm : ‖E.class'‖ ≤ E.γ := E.exists_class.choose_spec.2

/-! ### The weighted integrals -/

/-- The integrand `e^{iλu_ω}G_ω η_ν(ω)h(ξ)`. -/
def density {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ℝ × Space → Sphere → V)
    (p : ℝ × Space) (ξ : Space) : V :=
  (Complex.exp (Complex.I * ↑(‖ξ‖ * D.u (p.1,p.2,unit ξ))) * angularMul E.χ E.h ξ) • G p (unit ξ)

/-- The integrals `A^ν_G h = ∫_{𝒜_Λ} e^{iλu_ω}G_ω η_ν(ω)h(ξ) dξ`. -/
def op : CapFamily := fun _ _ _ G p => ∫ ξ in annulus (2^D.j), E.density G p ξ

/-- The weighted integral of an amplitude converges absolutely and is the integral over the annular
cap of the unweighted datum `η_ν h`. -/
theorem op_class {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {G : ℝ × Space → Sphere → V} (hG : D.Amplitude G) {p : ℝ × Space} (hp : p ∈ region S) :
    IntegrableOn (E.density G p) (annulus (2^D.j)) ∧ E.op V G p = D.op G E.class' p := by
  obtain ⟨h1,h2⟩ := D.op_eq hG E.class_represents hp
  have hm : MeasurableSet (annulus (2^D.j)) :=
    (annulus_support (by positivity)).compact.measurableSet
  have hs : D.sector ⊆ annulus (2^D.j) := fun ξ hξ => (D.mem_sector.mp hξ).1
  have h3 : ∀ ξ ∈ annulus (2^D.j) \ D.sector, E.density G p ξ = 0 := fun ξ hξ => by
    rw [density,E.weighted_datum.off ξ hξ.2,mul_zero,zero_smul]
  exact ⟨IntegrableOn.of_forall_sdiff_eq_zero h1 hm h3,
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm hs h3).trans h2.symm⟩

/-! ### Multipliers -/

/-- The datum `mh` for a Borel function m which is bounded by s on the annulus. -/
def scale (m : Space → ℂ) (s : ℝ) (hm : Measurable m) (hs : ∀ ξ ∈ annulus (2^D.j), ‖m ξ‖ ≤ s) :
    CapDatum D where
  χ := E.χ
  h := fun ξ => m ξ * E.h ξ
  borel := E.borel
  mem := E.mem
  off := E.off
  datum := (E.datum.mul hm hs).1

theorem annulus_nonempty (j : ℕ) (ν : Sphere) : (2:ℝ)^j • (ν : Space) ∈ annulus (2^j) := by
  have h1 : (0:ℝ) < 2^j := by positivity
  exact (Aggregation.Spectral.ray_annulus h1 ν).mpr ⟨by linarith,by linarith⟩

theorem scale_γ (m : Space → ℂ) (s : ℝ) (hm : Measurable m)
    (hs : ∀ ξ ∈ annulus (2^D.j), ‖m ξ‖ ≤ s) : (E.scale m s hm hs).γ ≤ s * E.γ := by
  have h0 : 0 ≤ s := (norm_nonneg _).trans (hs _ (annulus_nonempty D.j D.ν))
  have h1 : ENNReal.ofReal (E.scale m s hm hs).γ ≤ ENNReal.ofReal (s * E.γ) := by
    rw [ENNReal.ofReal_mul h0,ofReal_γ,ofReal_γ]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun ξ => ?_) 2
    change ‖((√(E.χ (unit ξ)) : ℝ) : ℂ) * (m ξ * E.h ξ)‖ ≤
      s * ‖((√(E.χ (unit ξ)) : ℝ) : ℂ) * E.h ξ‖
    by_cases hξ : ξ ∈ annulus (2^D.j)
    · rw [mul_left_comm,norm_mul]
      exact mul_le_mul_of_nonneg_right (hs ξ hξ) (norm_nonneg _)
    · rw [E.datum.off ξ hξ,mul_zero,mul_zero,norm_zero,mul_zero]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h0 E.γ_nonneg)).mp h1

theorem sector_bound {m : Space → ℂ} {s : ℝ} (hs : ∀ ξ ∈ D.sector, ‖m ξ‖ ≤ s) (ξ : Space) :
    ‖D.sector.indicator m ξ‖ ≤ s := by
  by_cases hξ : ξ ∈ D.sector
  · rw [indicator_of_mem hξ]
    exact hs ξ hξ
  · rw [indicator_of_notMem hξ,norm_zero]
    have h1 : (0:ℝ) < 2^D.j := by positivity
    refine (norm_nonneg _).trans (hs ((2:ℝ)^D.j • (D.ν : Space)) (D.mem_sector.mpr
      ⟨annulus_nonempty D.j D.ν,?_⟩))
    rw [TransportCap.Datum.unit_ray _ h1]
    exact D.spectral.center_mem

/-- The datum `mh` for a Borel function m on the annular cap which is bounded by s there and is
extended by zero off it. -/
def multiple (m : Space → ℂ) (s : ℝ) (hm : Measurable (D.sector.restrict m))
    (hs : ∀ ξ ∈ D.sector, ‖m ξ‖ ≤ s) : CapDatum D :=
  E.scale (D.sector.indicator m) s
    (TransportCap.extend_measurable D.spectral.spectrum_measurable hm)
      fun ξ _ => sector_bound hs ξ

theorem multiple_γ (m : Space → ℂ) (s : ℝ) (hm : Measurable (D.sector.restrict m))
    (hs : ∀ ξ ∈ D.sector, ‖m ξ‖ ≤ s) : (E.multiple m s hm hs).γ ≤ s * E.γ := E.scale_γ _ _ _ _

theorem radial_bound {j : ℕ} {ξ : Space} (hξ : ξ ∈ annulus (2^j)) :
    ‖((‖ξ‖ / 2^j : ℝ) : ℂ)‖ ≤ 2 := by
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  exact hξ.2

/-- The datum `(λ/Λ)h`. -/
def radial : CapDatum D := E.scale (fun ξ => ((‖ξ‖ / 2^D.j : ℝ) : ℂ)) 2
  (Complex.measurable_ofReal.comp (measurable_norm.div_const _)) fun _ hξ => radial_bound hξ

theorem radial_γ : E.radial.γ ≤ 2 * E.γ := E.scale_γ _ _ _ _

end CapDatum

end Curvature.Optical.CapProducts
