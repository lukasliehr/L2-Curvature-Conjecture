import Curvature.Aggregation.CapOperators
import Curvature.Optical.Buffer.AngularCap
import Curvature.Optical.Buffer.SlotContraction

/-!
# Families of cap integrals on a prepared angular cap

For Definitions `st:fd115-2:fixed-estimates` and `st:fd115-2:ray-estimates`. The estimates concern
the integrals `A_a h` for all amplitudes at once, either for a supported input of the cap at a
centre or for the weighted datum `η_ν h` of a cap system. On the slab and for amplitudes which are
continuous in the angle the second family is an instance of the first with a class of norm at most
`γ_ν(h)`. A bounded spectral multiplier gives another supported input.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.PhaseSlab

open Angular (Space Sphere σ)

/-! ### Multipliers on a spectral cap -/

namespace SpectralCap

variable (K : SpectralCap) {m : Space → ℂ} {c : ℝ}

/-- A Borel function which is bounded by `c` on the spectral set, extended by zero off it, acts on
the cap data with a factor `c`. -/
theorem exists_multiple (hm : Measurable (K.spectrum.restrict m)) (hc : ∀ ξ ∈ K.spectrum, ‖m ξ‖ ≤ c)
    (h : K.data) : ∃ k : K.data,
      ((k : Lp ℂ 2 (volume : Measure Space)) : Space → ℂ) =ᵐ[volume]
        (fun ξ => K.spectrum.indicator m ξ * (h : Lp ℂ 2 (volume : Measure Space)) ξ) ∧
      ‖k‖ ≤ c * ‖h‖ := by
  let f : Space → ℂ := (h : Lp ℂ 2 (volume : Measure Space))
  have hf : MemLp f 2 volume := Lp.memLp _
  have h1 : Measurable (K.spectrum.indicator m) :=
    TransportCap.extend_measurable K.spectrum_measurable hm
  have h0 : 0 ≤ c := by
    have h2 : (2*K.Λ) • (K.ν : Space) ∈ K.spectrum :=
      ⟨(2*K.Λ,K.ν),⟨⟨by linarith [K.Λ_pos],le_rfl⟩,K.center_mem⟩,rfl⟩
    exact (norm_nonneg _).trans (hc _ h2)
  have h2 (ξ : Space) : ‖K.spectrum.indicator m ξ * f ξ‖ ≤ c * ‖f ξ‖ := by
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hξ : ξ ∈ K.spectrum
    · rw [indicator_of_mem hξ]
      exact hc ξ hξ
    · rw [indicator_of_notMem hξ,norm_zero]
      exact h0
  have h3 : MemLp (fun ξ => K.spectrum.indicator m ξ * f ξ) 2 volume :=
    hf.of_le_mul (h1.aestronglyMeasurable.mul hf.1) (.of_forall h2)
  have h4 : h3.toLp _ ∈ K.data := by
    filter_upwards [h3.coeFn_toLp] with ξ h5 hξ
    rw [h5,indicator_of_notMem hξ,zero_mul]
  refine ⟨⟨h3.toLp _,h4⟩,h3.coeFn_toLp,?_⟩
  change ‖h3.toLp _‖ ≤ c * ‖(h : Lp ℂ 2 (volume : Measure Space))‖
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [h3.coeFn_toLp] with ξ h5
  rw [h5]
  exact h2 ξ

/-- The multiplier `λ/Λ` is at most two on the spectral set. -/
theorem ratio_le_two {ξ : Space} (hξ : ξ ∈ K.spectrum) : ‖((‖ξ‖ / K.Λ : ℝ) : ℂ)‖ ≤ 2 := by
  obtain ⟨⟨r,θ⟩,⟨hr,-⟩,rfl⟩ := hξ
  have h1 : 0 < r := (half_pos K.Λ_pos).trans_le hr.1
  rw [Complex.norm_real,Real.norm_of_nonneg (div_nonneg (norm_nonneg _) K.Λ_pos.le),
    div_le_iff₀ K.Λ_pos]
  exact (TransportCap.Datum.ray_norm θ h1).trans_le hr.2

end SpectralCap

/-! ### The slab volume is carried by the slab -/

section Volume

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [MeasurableSpace E]
    [BorelSpace E] (D : AngularGeometry.NormalSlab J E M)

theorem slabVolume_carrier : ∀ᵐ p ∂slabVolume D, p.1 ∈ J.carrier := by
  have hs : MeasurableSet {p : ℝ × M | p.1 ∉ J.carrier} :=
    ((carrier_measurable J).preimage measurable_fst).compl
  have h1 : flatVolume D {p : ℝ × M | p.1 ∉ J.carrier} = 0 := by
    rw [← lintegral_indicator_one hs,lintegral_flatVolume _ (measurable_one.indicator hs)]
    refine (setLIntegral_congr_fun (carrier_measurable J) (g := fun _ => 0) fun t ht => ?_).trans
      lintegral_zero
    have h2 (x : M) : {p : ℝ × M | p.1 ∉ J.carrier}.indicator (1 : ℝ × M → ℝ≥0∞) (t,x) = 0 :=
      indicator_of_notMem (fun h3 : t ∉ J.carrier => h3 ht) _
    simp only [h2,lintegral_zero]
  exact withDensity_absolutelyContinuous (flatVolume D) _ h1

end Volume

end Curvature.Optical.PhaseSlab
