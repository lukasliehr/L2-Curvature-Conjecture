import Curvature.Aggregation.TensorCoarea.Bundle
import Curvature.Aggregation.TensorCoarea.Lengths

/-!
# The angular coarea bound for tensor synthesis

Lemma `st:fm136-5:tensor-coarea`. The slab is `K × Σ` for a Borel set `K` of times, in particular
`[0,S] × Σ` with `0 ≤ S`. The amplitude is a jointly Borel section over the slab times `E` of a
Hermitian bundle over the slab and is bounded in the angle at every base point. The synthesis
`A_J g` converges absolutely, depends only on the class of the datum and is Borel on the slab and
on every slice. Its square is at most `|E|` times the angular square `R_J`, and the integral of
`R_J` over a slice, for `dV₀` and for `dV` is at most `2π B G² ‖λg‖₂²`. The norms `G` may be
infinite.
-/

open Bundle Filter Set Module Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal Real
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.TensorCoarea

open Angular (Space Sphere σ)
open Spectral (F integrand synthesis)
open Optical.PhaseSlab.SpectralCap (BorelSection)

/-- Integration of the pointwise Cauchy--Schwarz inequality. -/
theorem integrate_square {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {E : Set Sphere}
    {A R : Y → ℝ≥0∞} (h : ∀ y, A y^2 ≤ σ E * R y) :
    ∫⁻ y, A y^2 ∂μ ≤ σ E * ∫⁻ y, R y ∂μ :=
  (lintegral_mono h).trans_eq (lintegral_const_mul' _ _ (measure_ne_top σ E))

/-- The two estimates of a row together, for the norm. -/
theorem norm_of_squares {a s r c B G m : ℝ≥0∞} (h1 : a^2 ≤ s * r)
    (h2 : r ≤ c * (B * G^2) * m^2) : a ≤ (s * c * B)^(1/2:ℝ) * G * m := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  refine (h1.trans (mul_le_mul_right h2 s)).trans_eq ?_
  rw [mul_pow,mul_pow,root_square]
  ring

namespace LevelSlab

variable {K : Set ℝ} {X M : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [TopologicalSpace M] [ChartedSpace X M]
    (D : LevelSlab K X M) {t : ℝ} {E : Set Sphere} {g g' : Space → ℂ}

/-- The largest coarea factor of the third row, `sup n b_ω` over the slab and the angles in `E`. -/
def factor (E : Set Sphere) : ℝ≥0∞ :=
  ⨆ t ∈ K, ⨆ x : M, ⨆ θ ∈ E, ENNReal.ofReal (D.n (t,x) * D.b (t,x) θ)

theorem le_factor (ht : t ∈ K) (x : M) {θ : Sphere} (hθ : θ ∈ E) :
    ENNReal.ofReal (D.n (t,x) * D.b (t,x) θ) ≤ D.factor E := by
  refine le_trans ?_ (le_iSup₂ (f := fun t (_ : t ∈ K) => ⨆ x : M, ⨆ θ ∈ E,
    ENNReal.ofReal (D.n (t,x) * D.b (t,x) θ)) t ht)
  refine le_trans ?_ (le_iSup (fun x : M => ⨆ θ ∈ E,
    ENNReal.ofReal (D.n (t,x) * D.b (t,x) θ)) x)
  exact le_iSup₂ (f := fun θ (_ : θ ∈ E) => ENNReal.ofReal (D.n (t,x) * D.b (t,x) θ)) θ hθ

/-- For a lapse at most one, the third factor is at most a bound of `b_ω`. An empty supremum is
zero. -/
theorem factor_le [IsManifold 𝓘(ℝ,X) ∞ M] {β : ℝ} (hn : ∀ t ∈ K, ∀ x, D.n (t,x) ≤ 1)
    (hb : ∀ t ∈ K, ∀ x, ∀ θ ∈ E, D.b (t,x) θ ≤ β) : D.factor E ≤ ENNReal.ofReal β := by
  refine iSup₂_le fun t ht => iSup_le fun x => iSup₂_le fun θ hθ => ENNReal.ofReal_le_ofReal ?_
  exact (mul_le_of_le_one_left (D.b_pos ht x θ).le (hn t ht x)).trans (hb t ht x θ hθ)

/-- The points of the slab. -/
abbrev Slab (K : Set ℝ) (M : Type*) : Type _ := ↥(K ×ˢ (univ : Set M))

/-- The point `(t,x)` of the slab. -/
def point (ht : t ∈ K) (x : M) : Slab K M := ⟨(t,x),ht,mem_univ x⟩

variable [MeasurableSpace M]

omit [TopologicalSpace M] in
theorem point_measurable (ht : t ∈ K) : Measurable (point ht : M → Slab K M) :=
  (measurable_const.prodMk measurable_id).subtype_mk

omit [TopologicalSpace M] in
/-- The restriction of a Borel function on the slab to a slice is Borel. -/
theorem restrict_slice {Y : Type*} [MeasurableSpace Y] {f : ℝ × M → Y}
    (hf : Measurable fun p : Slab K M => f p) (ht : t ∈ K) : Measurable fun x => f (t,x) := by
  have h1 := hf.comp (point_measurable (M := M) ht)
  exact h1

variable [IsManifold 𝓘(ℝ,X) ∞ M] [BorelSpace M] [SecondCountableTopology M]

omit [IsManifold 𝓘(ℝ,X) ∞ M] in
theorem phase_measurable :
    Measurable (Function.uncurry fun (p : Slab K M) (θ : Sphere) => D.phase p θ) := by
  have h1 : Measurable fun z : Slab K M × Sphere => (z.1.val,z.2) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  refine (congrArg Measurable (funext fun z => ?_)).mpr (D.phaseExt_measurable.comp h1)
  exact (D.phaseExt_eq z.1.2.1 z.1.1.2 z.2).symm

section Measures

variable [MeasurableSpace X] [BorelSpace X]

/-- The measure `dV₀` on the slab. -/
def flat : Measure (Slab K M) := D.flatVolume.comap Subtype.val

/-- The measure `dV = n dV₀` on the slab. -/
def spacetime : Measure (Slab K M) := D.slabVolume.comap Subtype.val

omit [IsManifold 𝓘(ℝ,X) ∞ M] [MeasurableSpace X] [BorelSpace X] [BorelSpace M]
  [SecondCountableTopology M] in
include D in
theorem slab_measurable : MeasurableSet (K ×ˢ (univ : Set M)) := D.time.prod .univ

/-- Integrals over the slab for `dV₀`. -/
theorem lintegral_flat {f : ℝ × M → ℝ≥0∞} (hf : Measurable fun p : Slab K M => f p) :
    ∫⁻ p : Slab K M, f p ∂D.flat = ∫⁻ t in K, ∫⁻ x, f (t,x) ∂D.sliceVolume t := by
  classical
  have hS := D.slab_measurable
  have h1 : Measurable ((K ×ˢ (univ : Set M)).indicator f) := by
    refine measurable_of_restrict_of_restrict_compl hS ?_ ?_
    · exact (congrArg Measurable (funext fun p => indicator_of_mem p.2 f)).mpr hf
    · exact (congrArg Measurable (funext fun p => indicator_of_notMem p.2 f)).mpr
        (measurable_const (a := (0:ℝ≥0∞)))
  rw [flat,lintegral_subtype_comap hS,← lintegral_indicator hS,D.lintegral_flatVolume h1]
  refine setLIntegral_congr_fun D.time fun t ht => lintegral_congr fun x => ?_
  exact indicator_of_mem (show (t,x) ∈ K ×ˢ (univ : Set M) from ⟨ht,mem_univ x⟩) f

/-- Integrals over the slab for `dV`. -/
theorem lintegral_spacetime {f : ℝ × M → ℝ≥0∞} (hf : Measurable fun p : Slab K M => f p) :
    ∫⁻ p : Slab K M, f p ∂D.spacetime =
      ∫⁻ t in K, ∫⁻ x, ENNReal.ofReal (D.n (t,x)) * f (t,x) ∂D.sliceVolume t := by
  classical
  have hS := D.slab_measurable
  have h1 : Measurable ((K ×ˢ (univ : Set M)).indicator f) := by
    refine measurable_of_restrict_of_restrict_compl hS ?_ ?_
    · exact (congrArg Measurable (funext fun p => indicator_of_mem p.2 f)).mpr hf
    · exact (congrArg Measurable (funext fun p => indicator_of_notMem p.2 f)).mpr
        (measurable_const (a := (0:ℝ≥0∞)))
  rw [spacetime,lintegral_subtype_comap hS,← lintegral_indicator hS,D.lintegral_slabVolume h1]
  refine setLIntegral_congr_fun D.time fun t ht => lintegral_congr fun x => ?_
  exact congrArg (ENNReal.ofReal (D.n (t,x)) * ·)
    (indicator_of_mem (show (t,x) ∈ K ×ˢ (univ : Set M) from ⟨ht,mem_univ x⟩) f)

/-- The measure `dV₀` is carried by the slab. -/
theorem flat_ae : ∀ᵐ p ∂D.flatVolume, p ∈ K ×ˢ (univ : Set M) := by
  have hS := D.slab_measurable
  have h1 : Measurable ((K ×ˢ (univ : Set M))ᶜ.indicator fun _ => (1:ℝ≥0∞)) :=
    measurable_const.indicator hS.compl
  have h2 : ∫⁻ p, (K ×ˢ (univ : Set M))ᶜ.indicator (fun _ => (1:ℝ≥0∞)) p ∂D.flatVolume = 0 := by
    rw [D.lintegral_flatVolume h1]
    refine (setLIntegral_congr_fun D.time fun t ht => ?_).trans lintegral_zero
    refine (lintegral_congr fun x => ?_).trans lintegral_zero
    exact indicator_of_notMem (fun h : (t,x) ∈ (K ×ˢ (univ : Set M))ᶜ => h ⟨ht,mem_univ x⟩) _
  rw [lintegral_indicator hS.compl,setLIntegral_const,one_mul] at h2
  exact h2

theorem spacetime_ae : ∀ᵐ p ∂D.slabVolume, p ∈ K ×ˢ (univ : Set M) :=
  (withDensity_absolutelyContinuous _ _).ae_le D.flat_ae

/-- The integrals over the slab as integrals over the product. -/
theorem lintegral_flat_eq (f : ℝ × M → ℝ≥0∞) :
    ∫⁻ p : Slab K M, f p ∂D.flat = ∫⁻ p, f p ∂D.flatVolume := by
  rw [flat,lintegral_subtype_comap D.slab_measurable,Measure.restrict_eq_self_of_ae_mem D.flat_ae]

theorem lintegral_spacetime_eq (f : ℝ × M → ℝ≥0∞) :
    ∫⁻ p : Slab K M, f p ∂D.spacetime = ∫⁻ p, f p ∂D.slabVolume := by
  rw [spacetime,lintegral_subtype_comap D.slab_measurable,
    Measure.restrict_eq_self_of_ae_mem D.spacetime_ae]

variable {ρ : ℝ × M → Sphere → ℝ≥0∞}

/-- The second row for the length of the amplitude, with a bound `β` of `b_ω` on `E`. -/
theorem flat_row (hE : MeasurableSet E) (d : Moment E g) (hρ : BorelLength K E ρ) {β : ℝ}
    (hb : ∀ t ∈ K, ∀ x, ∀ θ ∈ E, D.b (t,x) θ ≤ β) :
    ∫⁻ p : Slab K M, D.square E g ρ p ∂D.flat ≤
      ENNReal.ofReal (2*π) * (ENNReal.ofReal β * D.faceNorm E ρ^2) * moment g^2 := by
  have h1 := D.density_row hE d hρ (w := fun _ => 1) measurable_const (B := ENNReal.ofReal β)
    ENNReal.ofReal_ne_top fun t ht x θ hθ => by
      rw [one_mul]
      exact ENNReal.ofReal_le_ofReal (hb t ht x θ hθ)
  simp only [one_mul] at h1
  rw [D.lintegral_flat (D.square_borel hE d hρ)]
  exact h1

/-- The third row for the length of the amplitude. -/
theorem spacetime_row (hE : MeasurableSet E) (d : Moment E g) (hρ : BorelLength K E ρ)
    (hn : ∀ t ∈ K, ∀ x, 0 ≤ D.n (t,x)) (hB : D.factor E ≠ ⊤) :
    ∫⁻ p : Slab K M, D.square E g ρ p ∂D.spacetime ≤
      ENNReal.ofReal (2*π) * (D.factor E * D.faceNorm E ρ^2) * moment g^2 := by
  have h1 := D.density_row hE d hρ D.lapse_measurable hB fun t ht x θ hθ => by
    rw [indicator_of_mem (show (t,x) ∈ K ×ˢ (univ : Set M) from ⟨ht,mem_univ x⟩),
      ← ENNReal.ofReal_mul (hn t ht x)]
    exact D.le_factor ht x hθ
  rw [D.lintegral_spacetime (D.square_borel hE d hρ)]
  refine le_trans (le_of_eq ?_) h1
  refine setLIntegral_congr_fun D.time fun t ht => lintegral_congr fun x => ?_
  exact congrArg (fun r => ENNReal.ofReal r * D.square E g ρ (t,x))
    (indicator_of_mem (show (t,x) ∈ K ×ˢ (univ : Set M) from ⟨ht,mem_univ x⟩) _).symm

end Measures

end LevelSlab

end Curvature.Aggregation.TensorCoarea
