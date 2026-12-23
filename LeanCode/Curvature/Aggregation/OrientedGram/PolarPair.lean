import Curvature.Aggregation.OrientedGram.RadialData
import Curvature.Measure.PolarIntegral

/-!
# Polar substitution in both frequencies

For an absolutely integrable function of two frequencies `ξ = λω`, `ξ' = λ'ω'` the integral is the
iterated integral with the two radii inside, for the product of the round measures of the two
angles. If the function is a factor of the two angles times the product of `e^{iλu(ω)} λ⁻¹ h(λω)`
with the conjugate of the primed term, the weights `λ²λ'²` leave `λ dλ` and `λ' dλ'` and the two
radial integrals are `H(u(ω),ω)` and the conjugate of `H(u(ω'),ω')`, off the null sets of the
exceptional angles in the two slots.
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology
noncomputable section

namespace Curvature.Aggregation.OrientedGram

open Angular (Space Sphere σ)
open Initial.RadialPlancherel (Z profile_apply)
open Spectral (Datum annulus)

private theorem rearrange {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) [SFinite μ] [SFinite ν] :
    MeasurePreserving (fun w : (α × α) × (β × β) => ((w.1.1,w.2.1),(w.1.2,w.2.2)))
      ((μ.prod μ).prod (ν.prod ν)) ((μ.prod ν).prod (μ.prod ν)) := by
  have e₁ := measurePreserving_prodAssoc μ μ (ν.prod ν)
  have e₂ := (MeasurePreserving.id μ).prod ((measurePreserving_prodAssoc μ ν ν).symm _)
  have e₃ := (MeasurePreserving.id μ).prod
    ((Measure.measurePreserving_swap (μ := μ) (ν := ν)).prod (MeasurePreserving.id ν))
  have e₄ := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc ν μ ν)
  have e₅ := (measurePreserving_prodAssoc μ ν (μ.prod ν)).symm _
  exact e₅.comp (e₄.comp (e₃.comp (e₂.comp e₁)))

/-- The integral over two frequencies, with the radii inside. -/
theorem pair_polar {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Space × Space → G}
    (hf : Integrable f volume) :
    Integrable (fun p : Sphere × Sphere => ∫ t : Ioi (0:ℝ) × Ioi (0:ℝ),
      f (t.1.val • (p.1 : Space),t.2.val • (p.2 : Space))
        ∂(Measure.volumeIoiPow 2).prod (Measure.volumeIoiPow 2)) (σ.prod σ) ∧
    ∫ z, f z = ∫ p : Sphere × Sphere, ∫ t : Ioi (0:ℝ) × Ioi (0:ℝ),
      f (t.1.val • (p.1 : Space),t.2.val • (p.2 : Space))
        ∂(Measure.volumeIoiPow 2).prod (Measure.volumeIoiPow 2) ∂σ.prod σ := by
  have h₁ := (measurePreserving_polar_three.prod measurePreserving_polar_three).comp
    (rearrange (Measure.volumeIoiPow 2) σ)
  have h₂ := h₁.integrable_comp_of_integrable hf
  have h₃ := integral_map h₁.aemeasurable (f := f)
    (by rw [h₁.map_eq]; exact hf.aestronglyMeasurable)
  rw [h₁.map_eq] at h₃
  exact ⟨h₂.integral_prod_right,h₃.trans (integral_prod_symm _ h₂)⟩

variable {h : Space → ℂ} {Λ : ℝ} {ν : Sphere}

/-- The radial integral of one slot is the radial representative with multiplier `1/λ`. -/
theorem radial_factor (hν : ν ∉ Z inverseRadius h) (v : ℝ) :
    ∫ r : Ioi (0:ℝ), Complex.exp (Complex.I * ↑(r.val*v)) * (((r.val : ℝ) : ℂ)⁻¹ *
      h (r.val • (ν : Space))) ∂Measure.volumeIoiPow 2 = radialH h v ν := by
  have h₁ : radialH h v ν = ∫ r in Ioi (0:ℝ),
      Complex.exp (Complex.I * ↑(r*v)) * ((r:ℂ) * h (r • (ν : Space))) := by
    rw [radialH,profile_apply hν]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp only [φ_inverse h ν hr,Atoms.FourierScale.kernel,mul_comm Complex.I]
  rw [h₁,Measure.volumeIoiPow,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_subtype_comap measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun r => ?_)
  have hr : ((r.val : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r.2.ne'
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,Complex.ofReal_pow]
  field_simp

/-- The integral over two frequencies of an angular factor times the product of the two radial
densities, the second one conjugated. -/
theorem section_polar (hΛ : 0 < Λ) (d : Datum (annulus Λ) h) {u : Sphere → ℝ}
    {A : Sphere × Sphere → ℂ} {f : Space × Space → ℂ} (hf : Integrable f volume)
    (h₁ : ∀ (r r' : Ioi (0:ℝ)) (θ θ' : Sphere), f (r.val • (θ : Space),r'.val • (θ' : Space)) =
      A (θ,θ') * ((Complex.exp (Complex.I * ↑(r.val*u θ)) * (((r.val : ℝ) : ℂ)⁻¹ *
          h (r.val • (θ : Space)))) *
        conj (Complex.exp (Complex.I * ↑(r'.val*u θ')) * (((r'.val : ℝ) : ℂ)⁻¹ *
          h (r'.val • (θ' : Space)))))) :
    Integrable (fun p : Sphere × Sphere => A p *
      (radialH h (u p.1) p.1 * conj (radialH h (u p.2) p.2))) (σ.prod σ) ∧
    ∫ z, f z = ∫ p : Sphere × Sphere, A p *
      (radialH h (u p.1) p.1 * conj (radialH h (u p.2) p.2)) ∂σ.prod σ := by
  obtain ⟨h₂,h₃⟩ := pair_polar hf
  have hg : ∀ᵐ ν ∂σ, ν ∉ Z inverseRadius h := (inverse_data hΛ d).good
  have h₄ : (fun p : Sphere × Sphere => ∫ t : Ioi (0:ℝ) × Ioi (0:ℝ),
      f (t.1.val • (p.1 : Space),t.2.val • (p.2 : Space))
        ∂(Measure.volumeIoiPow 2).prod (Measure.volumeIoiPow 2)) =ᵐ[σ.prod σ]
      fun p => A p * (radialH h (u p.1) p.1 * conj (radialH h (u p.2) p.2)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hg,
      Measure.quasiMeasurePreserving_snd.ae hg] with p hp hp'
    simp only [h₁]
    rw [integral_const_mul,← radial_factor hp,← radial_factor hp',← integral_conj]
    refine congrArg (A (p.1,p.2) * ·) ?_
    exact integral_prod_mul (L := ℂ) (μ := Measure.volumeIoiPow 2) (ν := Measure.volumeIoiPow 2)
      (fun r : Ioi (0:ℝ) => Complex.exp (Complex.I * ↑(r.val*u p.1)) * (((r.val : ℝ) : ℂ)⁻¹ *
        h (r.val • (p.1 : Space)))) fun r => conj (Complex.exp (Complex.I * ↑(r.val*u p.2)) *
          (((r.val : ℝ) : ℂ)⁻¹ * h (r.val • (p.2 : Space))))
  exact ⟨h₂.congr h₄,h₃.trans (integral_congr_ae h₄)⟩

end Curvature.Aggregation.OrientedGram
