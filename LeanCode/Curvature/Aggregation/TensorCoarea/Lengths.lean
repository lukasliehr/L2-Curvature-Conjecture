import Curvature.Aggregation.TensorCoarea.Core
import Curvature.Aggregation.TensorCoarea.Rows

/-!
# The three rows of the angular coarea bound

Lemma `st:fm136-5:tensor-coarea` for the length of the amplitude. The length is a jointly Borel
function on the slab times the angular set. The integral of the angular square over a slice, over
`dV₀ = dt dμ_t` and over `dV = n dV₀` is at most `2π B G² ‖λg‖₂²`, where `G` is the supremum over
all levels and all angles of the `L²` norm on the sections or on the faces, and `B` bounds the
coarea factor times the density of the measure.
-/

open Filter Set Module Manifold IsManifold MeasureTheory ProbabilityTheory
open scoped ContDiff Manifold Topology ENNReal Real
noncomputable section

namespace Curvature.Aggregation.TensorCoarea

open Angular (Space Sphere σ)

theorem length_square {Y : Type*} [MeasurableSpace Y] (f : Y → ℝ≥0∞) (μ : Measure Y) :
    eLpNorm f 2 μ^2 = ∫⁻ y, f y^2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero

theorem root_square (a : ℝ≥0∞) : (a^(1/2:ℝ))^2 = a := by
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num

namespace LevelSlab

variable {K : Set ℝ} {X M : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [TopologicalSpace M] [ChartedSpace X M]
    (D : LevelSlab K X M) {t : ℝ} {θ : Sphere} {E : Set Sphere} {g : Space → ℂ}
    {ρ : ℝ × M → Sphere → ℝ≥0∞}

/-- The phase as a function of the base point and the angle. -/
def phase (p : ℝ × M) (θ : Sphere) : ℝ := D.u (p.1,p.2,θ)

/-- The phase, extended by zero from the slab. -/
def phaseExt (p : ℝ × M) (θ : Sphere) : ℝ :=
  (K ×ˢ (univ : Set M)).indicator (fun p => D.phase p θ) p

theorem phaseExt_eq (ht : t ∈ K) (x : M) (θ : Sphere) : D.phaseExt (t,x) θ = D.phase (t,x) θ :=
  indicator_of_mem (show (t,x) ∈ K ×ˢ (univ : Set M) from ⟨ht,mem_univ x⟩) _

variable [MeasurableSpace M]

/-- A nonnegative function of the base point and the angle which is Borel on the slab times `E`. -/
def BorelLength (K : Set ℝ) (E : Set Sphere) (ρ : ℝ × M → Sphere → ℝ≥0∞) : Prop :=
  Measurable (((K ×ˢ (univ : Set M)) ×ˢ E).indicator (Function.uncurry ρ))

/-- The extension of a length by zero. -/
def lengthExt (K : Set ℝ) (E : Set Sphere) (ρ : ℝ × M → Sphere → ℝ≥0∞) (p : ℝ × M)
    (θ : Sphere) : ℝ≥0∞ := ((K ×ˢ (univ : Set M)) ×ˢ E).indicator (Function.uncurry ρ) (p,θ)

omit [MeasurableSpace M] [TopologicalSpace M] in
theorem lengthExt_eq (ht : t ∈ K) (hθ : θ ∈ E) (x : M) : lengthExt K E ρ (t,x) θ = ρ (t,x) θ :=
  indicator_of_mem (show ((t,x),θ) ∈ (K ×ˢ (univ : Set M)) ×ˢ E from ⟨⟨ht,mem_univ x⟩,hθ⟩) _

variable [IsManifold 𝓘(ℝ,X) ∞ M] [BorelSpace M] [SecondCountableTopology M]

/-- The first norm of the table, `sup_{v,ω} ‖J_ω‖_{L²(P_{t,v,ω},dA_t)}` over `ℝ × E`. -/
def sectionNorm (E : Set Sphere) (ρ : ℝ × M → Sphere → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ⨆ v : ℝ, ⨆ θ ∈ E, eLpNorm (fun x => ρ (t,x) θ) 2 (D.area t v θ)

/-- The second norm of the table, `sup_{v,ω} ‖J_ω‖_{L²(dt dA_t)}` over `ℝ × E`. The section at the
fixed level is followed through the time. -/
def faceNorm (E : Set Sphere) (ρ : ℝ × M → Sphere → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ v : ℝ, ⨆ θ ∈ E, (∫⁻ t in K, ∫⁻ x, ρ (t,x) θ^2 ∂D.area t v θ)^(1/2:ℝ)

theorem section_square_le (hθ : θ ∈ E) (v : ℝ) :
    ∫⁻ x, ρ (t,x) θ^2 ∂D.area t v θ ≤ D.sectionNorm E ρ t^2 := by
  rw [← length_square]
  refine pow_le_pow_left' (le_iSup_of_le v ?_) 2
  exact le_iSup₂ (f := fun θ (_ : θ ∈ E) => eLpNorm (fun x => ρ (t,x) θ) 2 (D.area t v θ)) θ hθ

theorem face_square_le (hθ : θ ∈ E) (v : ℝ) :
    ∫⁻ t in K, ∫⁻ x, ρ (t,x) θ^2 ∂D.area t v θ ≤ D.faceNorm E ρ^2 := by
  rw [← root_square (∫⁻ t in K, ∫⁻ x, ρ (t,x) θ^2 ∂D.area t v θ)]
  refine pow_le_pow_left' (le_iSup_of_le v ?_) 2
  exact le_iSup₂ (f := fun θ (_ : θ ∈ E) =>
    (∫⁻ t in K, ∫⁻ x, ρ (t,x) θ^2 ∂D.area t v θ)^(1/2:ℝ)) θ hθ

omit [IsManifold 𝓘(ℝ,X) ∞ M] in
theorem phaseExt_measurable : Measurable (Function.uncurry D.phaseExt) := by
  classical
  have hS : MeasurableSet ((K ×ˢ (univ : Set M)) ×ˢ (univ : Set Sphere)) :=
    (D.time.prod .univ).prod .univ
  have hc : ContinuousOn (Function.uncurry D.phase)
      ((K ×ˢ (univ : Set M)) ×ˢ (univ : Set Sphere)) :=
    D.continuous_u.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk
      continuous_snd)).continuousOn fun p hp => ⟨hp.1.1,mem_univ _⟩
  have h1 : Function.uncurry D.phaseExt = ((K ×ˢ (univ : Set M)) ×ˢ
      (univ : Set Sphere)).indicator (Function.uncurry D.phase) := by
    funext ⟨p,θ⟩
    by_cases hp : p ∈ K ×ˢ (univ : Set M)
    · have h2 : (p,θ) ∈ (K ×ˢ (univ : Set M)) ×ˢ (univ : Set Sphere) := ⟨hp,mem_univ _⟩
      rw [indicator_of_mem h2]
      exact indicator_of_mem hp fun p => D.phase p θ
    · have h2 : (p,θ) ∉ (K ×ˢ (univ : Set M)) ×ˢ (univ : Set Sphere) := fun h => hp h.1
      rw [indicator_of_notMem h2]
      exact indicator_of_notMem hp fun p => D.phase p θ
  rw [h1,← piecewise_eq_indicator]
  exact hc.measurable_piecewise continuousOn_const hS

/-- The angular square `R_J` of an amplitude with length `ρ`. -/
def square (E : Set Sphere) (g : Space → ℂ) (ρ : ℝ × M → Sphere → ℝ≥0∞) : ℝ × M → ℝ≥0∞ :=
  angularSquare E g D.phase ρ

omit [MeasurableSpace M] [IsManifold 𝓘(ℝ,X) ∞ M] [BorelSpace M] [SecondCountableTopology M] in
theorem square_eq (hE : MeasurableSet E) (ht : t ∈ K) (x : M) : D.square E g ρ (t,x) =
    angularSquare E g D.phaseExt (lengthExt K E ρ) (t,x) := by
  refine setLIntegral_congr_fun hE fun θ hθ => ?_
  rw [lengthExt_eq ht hθ,D.phaseExt_eq ht]

omit [IsManifold 𝓘(ℝ,X) ∞ M] in
/-- The square is Borel on the slab. -/
theorem square_borel (hE : MeasurableSet E) (d : Moment E g) (hρ : BorelLength K E ρ) :
    Measurable fun p : ↥(K ×ˢ (univ : Set M)) => D.square E g ρ p := by
  have h1 := (angularSquare_borel (ρ := lengthExt K E ρ) d D.phaseExt_measurable hρ).comp
    (measurable_subtype_coe (p := fun p => p ∈ K ×ˢ (univ : Set M)))
  refine (congrArg Measurable (funext fun p => ?_)).mpr h1
  exact D.square_eq hE p.2.1 p.1.2

variable [MeasurableSpace X] [BorelSpace X]

/-- The first row, on the slice at a fixed time. -/
theorem slice_row (hE : MeasurableSet E) (d : Moment E g) (hρ : BorelLength K E ρ) (ht : t ∈ K)
    {B : ℝ≥0∞} (hB : ∀ x, ∀ θ ∈ E, ENNReal.ofReal (D.b (t,x) θ) ≤ B) :
    ∫⁻ x, D.square E g ρ (t,x) ∂D.sliceVolume t ≤
      ENNReal.ofReal (2*π) * (B * D.sectionNorm E ρ t^2) * moment g^2 := by
  have hm : Measurable fun z : M × Sphere => ((t,z.1),z.2) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have h1 := angularSquare_le (μ := D.sliceVolume t) (φ := fun x θ => D.phaseExt (t,x) θ)
    (ρ := fun x θ => lengthExt K E ρ (t,x) θ) (C := B * D.sectionNorm E ρ t^2) hE d
    (D.phaseExt_measurable.comp hm) (Measurable.comp hρ hm) fun θ hθ ψ hψ => by
      simp only [lengthExt_eq ht hθ,D.phaseExt_eq ht]
      have h2 : Measurable fun x : M => ρ (t,x) θ^2 := by
        have h3 : Measurable fun x : M => lengthExt K E ρ (t,x) θ^2 :=
          (Measurable.comp hρ (measurable_prodMk_left.prodMk measurable_const)).pow_const 2
        simpa only [lengthExt_eq ht hθ] using h3
      exact D.slice_bound ht (fun x => hB x θ hθ) h2 (fun v => D.section_square_le hθ v) hψ
  refine le_trans (lintegral_mono fun x => ?_) h1
  exact (D.square_eq hE ht x).le

/-- The common form of the second and the third row, with a density `w` with respect to `dV₀`. -/
theorem density_row (hE : MeasurableSet E) (d : Moment E g) (hρ : BorelLength K E ρ)
    {w : ℝ × M → ℝ≥0∞} (hw : Measurable w) {B : ℝ≥0∞} (hB' : B ≠ ⊤)
    (hB : ∀ t ∈ K, ∀ x, ∀ θ ∈ E, w (t,x) * ENNReal.ofReal (D.b (t,x) θ) ≤ B) :
    ∫⁻ t in K, ∫⁻ x, w (t,x) * D.square E g ρ (t,x) ∂D.sliceVolume t ≤
      ENNReal.ofReal (2*π) * (B * D.faceNorm E ρ^2) * moment g^2 := by
  have h0 := angularSquare_borel (ρ := lengthExt K E ρ) d D.phaseExt_measurable hρ
  have h1 := angularSquare_le (μ := D.flatVolume.withDensity w) (φ := D.phaseExt)
    (ρ := lengthExt K E ρ) (C := B * D.faceNorm E ρ^2) hE d D.phaseExt_measurable hρ
    fun θ hθ ψ hψ => by
      have h2 : Measurable fun p : ℝ × M => lengthExt K E ρ p θ^2 :=
        (Measurable.comp hρ (measurable_id.prodMk measurable_const)).pow_const 2
      have h3 : Measurable fun p : ℝ × M => D.phaseExt p θ :=
        D.phaseExt_measurable.comp (measurable_id.prodMk measurable_const)
      have h4 : Measurable fun p : ℝ × M => lengthExt K E ρ p θ^2 * ψ (D.phaseExt p θ) :=
        h2.mul (hψ.comp h3)
      rw [lintegral_withDensity_eq_lintegral_mul _ hw h4,D.lintegral_flatVolume (hw.mul h4)]
      have h5 := D.slab_bound (θ := θ) hB' hw (fun t ht x => hB t ht x θ hθ) h2
        (G := D.faceNorm E ρ^2) (fun v => by
          refine le_trans (le_of_eq ?_) (D.face_square_le hθ v)
          refine setLIntegral_congr_fun D.time fun t ht => lintegral_congr fun x => ?_
          exact congrArg (·^2) (lengthExt_eq ht hθ x)) hψ
      refine le_trans (le_of_eq ?_) h5
      refine setLIntegral_congr_fun D.time fun t ht => lintegral_congr fun x => ?_
      change w (t,x) * (lengthExt K E ρ (t,x) θ^2 * ψ (D.phaseExt (t,x) θ)) = _
      rw [D.phaseExt_eq ht,mul_assoc]
      rfl
  rw [lintegral_withDensity_eq_lintegral_mul _ hw h0,D.lintegral_flatVolume (hw.mul h0)] at h1
  refine le_trans (le_of_eq ?_) h1
  refine setLIntegral_congr_fun D.time fun t ht => lintegral_congr fun x => ?_
  exact congrArg (w (t,x) * ·) (D.square_eq hE ht x)

end LevelSlab

end Curvature.Aggregation.TensorCoarea
