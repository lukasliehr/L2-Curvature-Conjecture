import Curvature.Aggregation.TensorCoarea.Main

/-!
# The angular coarea bound, statement for bundles and for fixed fibres

Lemma `st:fm136-5:tensor-coarea` in full. `tensor_coarea` treats a jointly Borel section over the
slab times `E` of a complex vector bundle of finite rank over the slab with norms which are
continuous on the total space. `fixed_coarea` is the version for amplitudes with values in a fixed
finite-dimensional fibre, for instance scalars or arrays.
-/

open Bundle Filter Set Module Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal Real
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.TensorCoarea.LevelSlab

open Angular (Space Sphere σ)
open Spectral (F integrand synthesis)
open Optical.PhaseSlab.SpectralCap (BorelSection)

variable {K : Set ℝ} {X M : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [TopologicalSpace M] [ChartedSpace X M]
    (D : LevelSlab K X M) {t : ℝ} {E : Set Sphere} {g : Space → ℂ}

section Length

variable {V : Slab K M → Type*} [∀ p, NormedAddCommGroup (V p)]

open Classical in
/-- The length `|J_θ(t,x)|` of an amplitude, zero off the slab. -/
def length (J : ∀ p : Slab K M, Sphere → V p) (p : ℝ × M) (θ : Sphere) : ℝ≥0∞ :=
  if hp : p ∈ K ×ˢ (univ : Set M) then ‖J ⟨p,hp⟩ θ‖ₑ else 0

omit [TopologicalSpace M] in
theorem length_eq (J : ∀ p : Slab K M, Sphere → V p) (p : Slab K M) (θ : Sphere) :
    length J p θ = ‖J p θ‖ₑ := dif_pos p.2

omit [TopologicalSpace M] in
/-- Borel measurability of the length, from the extension by zero. -/
theorem length_measurable [MeasurableSpace M] {J : ∀ p : Slab K M, Sphere → V p}
    (hS : MeasurableSet (K ×ˢ (univ : Set M)))
    (h : Measurable fun z : Slab K M × Sphere => ‖E.indicator (J z.1) z.2‖) :
    BorelLength K E (length J) := by
  have hS' : MeasurableSet ((K ×ˢ (univ : Set M)) ×ˢ (univ : Set Sphere)) := hS.prod .univ
  refine measurable_of_restrict_of_restrict_compl hS' ?_ ?_
  · have h1 : Measurable fun z : ↥((K ×ˢ (univ : Set M)) ×ˢ (univ : Set Sphere)) =>
        ((⟨z.1.1,z.2.1⟩,z.1.2) : Slab K M × Sphere) :=
      (measurable_fst.comp measurable_subtype_coe).subtype_mk.prodMk
        (measurable_snd.comp measurable_subtype_coe)
    refine (congrArg Measurable (funext fun z => ?_)).mpr (h.comp h1).enorm
    obtain ⟨⟨p,θ⟩,hp⟩ := z
    change ((K ×ˢ (univ : Set M)) ×ˢ E).indicator (Function.uncurry (length J)) (p,θ) =
      ‖‖E.indicator (J ⟨p,hp.1⟩) θ‖‖ₑ
    rw [enorm_norm]
    by_cases hθ : θ ∈ E
    · rw [indicator_of_mem (show (p,θ) ∈ (K ×ˢ (univ : Set M)) ×ˢ E from ⟨hp.1,hθ⟩),
        indicator_of_mem hθ]
      exact length_eq J ⟨p,hp.1⟩ θ
    · rw [indicator_of_notMem fun hq : (p,θ) ∈ (K ×ˢ (univ : Set M)) ×ˢ E => hθ hq.2,
        indicator_of_notMem hθ,enorm_zero]
  · refine (congrArg Measurable (funext fun z => ?_)).mpr (measurable_const (a := (0:ℝ≥0∞)))
    exact indicator_of_notMem (fun hq => z.2 ⟨hq.1,mem_univ _⟩) _

/-- The angular square `R_J(t,x) = ∫_E |J_θ|²|F_g(u_θ,θ)|² dθ` of an amplitude. -/
def tensorSquare (E : Set Sphere) (g : Space → ℂ) (J : ∀ p : Slab K M, Sphere → V p)
    (p : Slab K M) : ℝ≥0∞ := ∫⁻ θ in E, ‖J p θ‖ₑ^2 * ‖F g (D.phase p θ) θ‖ₑ^2 ∂σ

theorem tensorSquare_eq (J : ∀ p : Slab K M, Sphere → V p) (p : Slab K M) :
    D.tensorSquare E g J p = D.square E g (length J) p :=
  lintegral_congr fun θ => by rw [length_eq]

end Length

variable [IsManifold 𝓘(ℝ,X) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace X] [BorelSpace X]

section Bundle

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [MeasurableSpace W] [BorelSpace W] {V : Slab K M → Type*} [TopologicalSpace (TotalSpace W V)]
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)] [FiberBundle W V]
    [VectorBundle ℂ W V] {J : ∀ p : Slab K M, Sphere → V p}

/-- Lemma `st:fm136-5:tensor-coarea`. The amplitude `J` is a jointly Borel section over the slab
times the Borel set `E` of angles, bounded in the angle at every base point, and the datum `g` is in
`L¹(dξ)` with `|ξ|g` in `L²(dξ)` and with directions in `E`. The synthesis `A = A_J g` converges
absolutely at every point, does not depend on the representative and is a Borel section over the
slab and over every slice. The same holds for the square `R = R_J`. In every row of the table the
integral of `|A|²` is at most `|E| ∫ R`, and the integral of `R` is at most `2π B G² ‖λg‖₂²`. -/
theorem tensor_coarea (hV : Continuous fun v : TotalSpace W V => ‖v.2‖) (hE : MeasurableSet E)
    (d : Moment E g) (hJ : AngularSection W E J) {β : ℝ}
    (hn : ∀ t ∈ K, ∀ x, D.n (t,x) ∈ Ioc 0 1) (hb : ∀ t ∈ K, ∀ x, ∀ θ, D.b (t,x) θ ≤ β) :
    let A (p : Slab K M) : V p := synthesis (D.phase p) (J p) g
    let R : Slab K M → ℝ≥0∞ := D.tensorSquare E g J
    (∀ p : Slab K M, Integrable (integrand (D.phase p) (J p) g) volume) ∧
    (∀ g', Measurable g' → g =ᵐ[volume] g' → ∀ p : Slab K M,
      A p = synthesis (D.phase p) (J p) g' ∧ R p = D.tensorSquare E g' J p) ∧
    (BorelSection W A ∧ ∀ (t : ℝ) (ht : t ∈ K)
      (e : Trivialization W (TotalSpace.proj : TotalSpace W V → Slab K M))
      [MemTrivializationAtlas e], Measurable fun x : {x : M // point ht x ∈ e.baseSet} =>
        (e ⟨point ht x,A (point ht x)⟩).2) ∧
    (Measurable R ∧ ∀ (t : ℝ) (ht : t ∈ K), Measurable fun x => R (point ht x)) ∧
    (∀ p, ‖A p‖ₑ^2 ≤ σ E * R p) ∧
    (∀ (t : ℝ) (ht : t ∈ K),
      ∫⁻ x, ‖A (point ht x)‖ₑ^2 ∂D.sliceVolume t ≤
        σ E * ∫⁻ x, R (point ht x) ∂D.sliceVolume t ∧
      ∫⁻ x, R (point ht x) ∂D.sliceVolume t ≤ ENNReal.ofReal (2*π) *
        (ENNReal.ofReal β * D.sectionNorm E (length J) t^2) * moment g^2) ∧
    (∫⁻ p, ‖A p‖ₑ^2 ∂D.flat ≤ σ E * ∫⁻ p, R p ∂D.flat ∧
      ∫⁻ p, R p ∂D.flat ≤ ENNReal.ofReal (2*π) *
        (ENNReal.ofReal β * D.faceNorm E (length J)^2) * moment g^2) ∧
    (∫⁻ p, ‖A p‖ₑ^2 ∂D.spacetime ≤ σ E * ∫⁻ p, R p ∂D.spacetime ∧
      ∫⁻ p, R p ∂D.spacetime ≤ ENNReal.ofReal (2*π) *
        (D.factor E * D.faceNorm E (length J)^2) * moment g^2) ∧
    D.factor E ≤ ENNReal.ofReal β := by
  intro A R
  have hφ := D.phase_measurable
  have hρ : BorelLength K E (length J) := length_measurable D.slab_measurable
    (norm_borel hV (s := fun p => E.indicator (J p)) fun e _ => hJ.extension hE e)
  have hA : BorelSection W A := hJ.synthesis_borel hE d hφ
  have hR : R = fun p : Slab K M => D.square E g (length J) p := funext (D.tensorSquare_eq J)
  have hR' : Measurable R := hR ▸ D.square_borel hE d hρ
  have hs : ∀ p, ‖A p‖ₑ^2 ≤ σ E * R p := hJ.point_square hE d hφ
  have hB : D.factor E ≤ ENNReal.ofReal β :=
    D.factor_le (fun t ht x => (hn t ht x).2) fun t ht x θ _ => hb t ht x θ
  refine ⟨hJ.integrable hE d hφ,fun g' hg he p => ⟨Moment.synthesis_class _ _ he,?_⟩,
    ⟨hA,fun t ht e _ => ?_⟩,⟨hR',fun t ht => hR'.comp (point_measurable ht)⟩,hs,
    fun t ht => ⟨integrate_square fun x => hs (point ht x),?_⟩,⟨integrate_square hs,?_⟩,
    ⟨integrate_square hs,?_⟩,hB⟩
  · exact angularSquare_congr (φ := fun p : Slab K M => D.phase p) (ρ := fun p θ => ‖J p θ‖ₑ)
      d hg he p
  · have h1 : Measurable fun x : {x : M // point ht x ∈ e.baseSet} =>
        (⟨point ht x.1,x.2⟩ : e.baseSet) :=
      ((point_measurable ht).comp measurable_subtype_coe).subtype_mk
    exact (hA e).comp h1
  · rw [hR]
    exact D.slice_row hE d hρ ht fun x θ _ => ENNReal.ofReal_le_ofReal (hb t ht x θ)
  · rw [hR]
    exact D.flat_row hE d hρ fun t ht x θ _ => hb t ht x θ
  · rw [hR]
    exact D.spacetime_row hE d hρ (fun t ht x => (hn t ht x).1.le)
      (hB.trans_lt ENNReal.ofReal_lt_top).ne

end Bundle

section Fixed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [MeasurableSpace V] [BorelSpace V] {J : ℝ × M → Sphere → V}

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [TopologicalSpace M]
  [ChartedSpace X M] [IsManifold 𝓘(ℝ,X) ∞ M] [BorelSpace M] [SecondCountableTopology M]
  [MeasurableSpace X] [BorelSpace X] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [BorelSpace V] in
variable (K) in
/-- An amplitude with values in a fixed fibre, Borel on the slab times `E` and bounded in the angle
at every base point. The other values are irrelevant. -/
structure FixedSection (E : Set Sphere) (J : ℝ × M → Sphere → V) : Prop where
  borel : Measurable fun z : Slab K M × E => J z.1 z.2
  bounded : ∀ t ∈ K, ∀ x, ∃ C, ∀ θ ∈ E, ‖J (t,x) θ‖ ≤ C

namespace FixedSection

variable (hJ : FixedSection K E J) (hE : MeasurableSet E)
include hJ hE

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] [BorelSpace V] [TopologicalSpace M] [BorelSpace M]
  [SecondCountableTopology M] in
theorem extension : Measurable fun z : Slab K M × Sphere => E.indicator (J z.1) z.2 :=
  extend_borel hE (f := fun (p : Slab K M) θ => J p θ) hJ.borel

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] [BorelSpace V] [TopologicalSpace M] [BorelSpace M]
  [SecondCountableTopology M] in
theorem fibre_measurable (ht : t ∈ K) (x : M) : Measurable (E.indicator (J (t,x))) :=
  (hJ.extension hE).comp (measurable_prodMk_left (x := point ht x))

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] [IsManifold 𝓘(ℝ,X) ∞ M] [BorelSpace M]
  [SecondCountableTopology M] [MeasurableSpace X] [BorelSpace X] in
include D in
theorem length_borel : BorelLength K E fun p θ => ‖J p θ‖ₑ := by
  have h1 := length_measurable (E := E) (J := fun p : Slab K M => J p) D.slab_measurable
    (hJ.extension hE).norm
  refine (congrArg Measurable (indicator_congr fun z hz => ?_)).mp h1
  exact length_eq (fun p : Slab K M => J p) ⟨z.1,hz.1⟩ z.2

variable (d : Moment E g)
include d

omit [IsManifold 𝓘(ℝ,X) ∞ M] [MeasurableSpace X] [BorelSpace X] in
theorem integrable (ht : t ∈ K) (x : M) :
    Integrable (integrand (D.phase (t,x)) (J (t,x)) g) volume := by
  letI := FiniteDimensional.proper ℂ V
  exact d.integrable (D.phase_measurable.of_uncurry_left (x := point ht x))
    (hJ.fibre_measurable hE ht x).stronglyMeasurable (hJ.bounded t ht x)

omit [IsManifold 𝓘(ℝ,X) ∞ M] [MeasurableSpace X] [BorelSpace X] in
theorem point_square (ht : t ∈ K) (x : M) : ‖synthesis (D.phase (t,x)) (J (t,x)) g‖ₑ^2 ≤
    σ E * D.square E g (fun p θ => ‖J p θ‖ₑ) (t,x) := by
  letI := FiniteDimensional.proper ℂ V
  letI := FiniteDimensional.complete ℂ V
  exact d.point_square (D.phase_measurable.of_uncurry_left (x := point ht x))
    (hJ.fibre_measurable hE ht x).stronglyMeasurable (hJ.bounded t ht x) hE

omit [IsManifold 𝓘(ℝ,X) ∞ M] [MeasurableSpace X] [BorelSpace X] in
theorem synthesis_measurable :
    Measurable fun p : Slab K M => synthesis (D.phase p) (J p) g := by
  letI := FiniteDimensional.proper ℂ V
  letI := FiniteDimensional.complete ℂ V
  have h1 := (Spectral.synthesis_borel D.phase_measurable
    (a := fun (p : Slab K M) => E.indicator (J p)) (hJ.extension hE).stronglyMeasurable
    d.borel).measurable
  exact (congrArg Measurable (funext fun p : Slab K M =>
    d.synthesis_indicator (D.phase p) (J p))).mp h1

end FixedSection

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_square {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (f : Y → V) :
    eLpNorm f 2 μ^2 = ∫⁻ y, ‖f y‖ₑ^2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero

/-- Lemma `st:fm136-5:tensor-coarea` for amplitudes with values in a fixed fibre. -/
theorem fixed_coarea (hE : MeasurableSet E) (d : Moment E g) (hJ : FixedSection K E J) {β : ℝ}
    (hn : ∀ t ∈ K, ∀ x, D.n (t,x) ∈ Ioc 0 1) (hb : ∀ t ∈ K, ∀ x, ∀ θ, D.b (t,x) θ ≤ β) :
    let A (p : ℝ × M) : V := synthesis (D.phase p) (J p) g
    let N (p : ℝ × M) (θ : Sphere) : ℝ≥0∞ := ‖J p θ‖ₑ
    let R : ℝ × M → ℝ≥0∞ := D.square E g N
    (∀ t ∈ K, ∀ x, Integrable (integrand (D.phase (t,x)) (J (t,x)) g) volume) ∧
    (∀ g', Measurable g' → g =ᵐ[volume] g' → ∀ t ∈ K, ∀ x,
      A (t,x) = synthesis (D.phase (t,x)) (J (t,x)) g' ∧ R (t,x) = D.square E g' N (t,x)) ∧
    ((Measurable fun p : Slab K M => A p) ∧ ∀ t ∈ K, Measurable fun x => A (t,x)) ∧
    ((Measurable fun p : Slab K M => R p) ∧ ∀ t ∈ K, Measurable fun x => R (t,x)) ∧
    (∀ t ∈ K, ∀ x, ‖A (t,x)‖ₑ^2 ≤ σ E * R (t,x)) ∧
    (∀ t ∈ K, eLpNorm (fun x => A (t,x)) 2 (D.sliceVolume t)^2 ≤
        σ E * ∫⁻ x, R (t,x) ∂D.sliceVolume t ∧
      ∫⁻ x, R (t,x) ∂D.sliceVolume t ≤ ENNReal.ofReal (2*π) *
        (ENNReal.ofReal β * D.sectionNorm E N t^2) * moment g^2) ∧
    (eLpNorm A 2 D.flatVolume^2 ≤ σ E * ∫⁻ p, R p ∂D.flatVolume ∧
      ∫⁻ p, R p ∂D.flatVolume ≤ ENNReal.ofReal (2*π) *
        (ENNReal.ofReal β * D.faceNorm E N^2) * moment g^2) ∧
    (eLpNorm A 2 D.slabVolume^2 ≤ σ E * ∫⁻ p, R p ∂D.slabVolume ∧
      ∫⁻ p, R p ∂D.slabVolume ≤ ENNReal.ofReal (2*π) *
        (D.factor E * D.faceNorm E N^2) * moment g^2) ∧
    D.factor E ≤ ENNReal.ofReal β := by
  intro A N R
  have hρ : BorelLength K E N := hJ.length_borel D hE
  have hA : Measurable fun p : Slab K M => A p := hJ.synthesis_measurable D hE d
  have hR : Measurable fun p : Slab K M => R p := D.square_borel hE d hρ
  have hs : ∀ t ∈ K, ∀ x, ‖A (t,x)‖ₑ^2 ≤ σ E * R (t,x) :=
    fun t ht x => hJ.point_square D hE d ht x
  have hB : D.factor E ≤ ENNReal.ofReal β :=
    D.factor_le (fun t ht x => (hn t ht x).2) fun t ht x θ _ => hb t ht x θ
  refine ⟨fun t ht x => hJ.integrable D hE d ht x,
    fun g' hg he t ht x => ⟨Moment.synthesis_class _ _ he,?_⟩,
    ⟨hA,fun t ht => restrict_slice hA ht⟩,⟨hR,fun t ht => restrict_slice hR ht⟩,
    hs,fun t ht => ⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,hB⟩
  · exact angularSquare_congr (φ := D.phase) (ρ := N) d hg he (t,x)
  · rw [norm_square]
    exact integrate_square (hs t ht)
  · exact D.slice_row hE d hρ ht fun x θ _ => ENNReal.ofReal_le_ofReal (hb t ht x θ)
  · rw [norm_square,← D.lintegral_flat_eq,← D.lintegral_flat_eq]
    exact integrate_square fun p : Slab K M => hs p.1.1 p.2.1 p.1.2
  · rw [← D.lintegral_flat_eq]
    exact D.flat_row hE d hρ fun t ht x θ _ => hb t ht x θ
  · rw [norm_square,← D.lintegral_spacetime_eq,← D.lintegral_spacetime_eq]
    exact integrate_square fun p : Slab K M => hs p.1.1 p.2.1 p.1.2
  · rw [← D.lintegral_spacetime_eq]
    exact D.spacetime_row hE d hρ (fun t ht x => (hn t ht x).1.le)
      (hB.trans_lt ENNReal.ofReal_lt_top).ne

end Fixed

end Curvature.Aggregation.TensorCoarea.LevelSlab
