import Curvature.Measure.Coarea.Background.Volume
import Curvature.Measure.Coarea.Background.Extension
import Curvature.Measure.Coarea.Background.Interval
import Curvature.Elliptic.CZBackground.Measure
import Curvature.Fourier.Background.MeasureRules
import Curvature.Geometry.HarmonicBackground
import Curvature.Optical.Background
import Curvature.Parabolic.Background.Calculus

/-!
# Product integration and calculus for coarea

Remark 30.1 (`st:coarea:background`). The one-sided Tonelli statements
use `Elliptic.CZ.tonelli_right` and `Elliptic.CZ.tonelli_left`. For both
orders see `Fourier.tonelli` and `Wave.product_integrals`.
`Wave.finite_measure_decomposition` supplies the σ-finite case.
The inverse, compactness and extrema results are `smoothLocalInverse`,
`Optical.compact_iff_closed_bounded` and `Optical.compact_extrema`.

The calculus clauses also use `GeometryBackground.chain` and the interval
lemmas above. For convergence and localization use `Wave.increasing_integral`,
`Wave.dominated_integral_seq`, `HarmonicBackground.norm_integral`,
`HarmonicBackground.second_countable_cover` and `Parabolic.smooth_transition`.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix
noncomputable section

namespace Curvature.Coarea

section Product

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

theorem sfinite_iff (μ : Measure X) :
    SFinite μ ↔ ∃ m : ℕ → Measure X, (∀ n, IsFiniteMeasure (m n)) ∧ μ = Measure.sum m :=
  ⟨fun _ => SFinite.out',fun h => ⟨h⟩⟩

/-- Neither the section statements nor their integrability hypotheses
need a scalar multiplication on E. -/
theorem integrable_sections [NormedAddCommGroup E] [SFinite μ] [SFinite ν]
    {f : X × Y → E} (hf : Integrable f (μ.prod ν)) :
    (∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν) ∧
      ∀ᵐ y ∂ν, Integrable (fun x => f (x,y)) μ :=
  ⟨integrable_section_ae hf,hf.prod_left_ae⟩

theorem subspace_borel [TopologicalSpace X] [BorelSpace X] (S : Set X) :
    BorelSpace S := inferInstance

theorem continuous_measurable [TopologicalSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [BorelSpace Y] {f : X → Y} (hf : Continuous f) :
    Measurable f := hf.measurable

theorem product_borel (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopologyEither X Y] : BorelSpace (X × Y) :=
  inferInstance

theorem measurable_projections (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] :
    Measurable (Prod.fst : X × Y → X) ∧ Measurable (Prod.snd : X × Y → Y) :=
  ⟨measurable_fst,measurable_snd⟩

theorem product_volume (X Y : Type*) [MeasureSpace X] [MeasureSpace Y] :
    (volume : Measure (X × Y)) = (volume : Measure X).prod (volume : Measure Y) :=
  Measure.volume_eq_prod X Y

theorem coordinate_measures (ι : Type*) [Fintype ι] (a b : ι → ℝ) :
    MeasurePreserving (@WithLp.ofLp 2 (ι → ℝ)) volume volume ∧
    MeasurePreserving (@WithLp.toLp 2 (ι → ℝ)) volume volume ∧
    volume (Icc a b) = (∏ i, ENNReal.ofReal (b i - a i)) ∧
    volume (univ.pi fun i => Ioo (a i) (b i)) = ∏ i, ENNReal.ofReal (b i - a i) :=
  ⟨PiLp.volume_preserving_ofLp ι,PiLp.volume_preserving_toLp ι,
    Real.volume_Icc_pi,Real.volume_pi_Ioo⟩

end Product

section Calculus

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {k : ℕ∞ω}

theorem euclidean_proper (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ProperSpace E := FiniteDimensional.proper ℝ E

theorem bilinear_rule {B : E × F → G} (hB : IsBoundedBilinearMap ℝ B) (p : E × F) :
    HasFDerivAt B (hB.deriv p) p ∧ ∀ q, hB.deriv p q = B (p.1,q.2) + B (q.1,p.2) :=
  ⟨hB.hasFDerivAt p,hB.deriv_apply p⟩

theorem bilinear_chain {B : E × F → G} (hB : IsBoundedBilinearMap ℝ B)
    {f : H → E} {g : H → F} {x : H} {L : H →L[ℝ] E} {M : H →L[ℝ] F}
    (hf : HasFDerivAt f L x) (hg : HasFDerivAt g M x) :
    ∃ D : H →L[ℝ] G, HasFDerivAt (fun z => B (f z,g z)) D x ∧
      ∀ v, D v = B (f x,M v) + B (L v,g x) :=
  ⟨_,(hB.hasFDerivAt _).comp x (hf.prodMk hg),fun _ => hB.deriv_apply _ _⟩

theorem smooth_composition {f : E → F} {g : F → G} :
    (ContDiff ℝ k f → ContDiff ℝ k g → ContDiff ℝ k (g ∘ f)) ∧
    ∀ {S : Set E} {T : Set F}, ContDiffOn ℝ k f S → MapsTo f S T →
      ContDiffOn ℝ k g T → ContDiffOn ℝ k (g ∘ f) S :=
  ⟨fun hf hg => hg.comp hf,fun hf hm hg => hg.comp hf hm⟩

theorem smooth_sum {S : Set E} {f g : E → F}
    (hf : ContDiffOn ℝ k f S) (hg : ContDiffOn ℝ k g S) :
    ContDiffOn ℝ k (f+g) S := hf.add hg

theorem smooth_product {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {S : Set E} {f g : E → A} (hf : ContDiffOn ℝ k f S) (hg : ContDiffOn ℝ k g S) :
    ContDiffOn ℝ k (f*g) S := hf.mul hg

theorem real_power (k : ℕ∞ω) (t α : ℝ) :
    (0 < t → t ^ α = Real.exp (α * Real.log t)) ∧
    (t ≠ 0 → ContDiffAt ℝ k (fun x : ℝ => x ^ α) t) ∧
    (t ≠ 0 ∨ 1 ≤ α → HasDerivAt (fun x : ℝ => x ^ α) (α * t ^ (α-1)) t) :=
  ⟨fun ht => by rw [Real.rpow_def_of_pos ht,mul_comm],Real.contDiffAt_rpow_const_of_ne,
    Real.hasDerivAt_rpow_const⟩

theorem logarithm (k : ℕ∞ω) (x : ℝ) :
    Real.log x = Real.log |x| ∧ Real.log 0 = 0 ∧ Real.log 1 = 0 ∧
      (ContDiffAt ℝ k Real.log x ↔ x ≠ 0) ∧ (x ≠ 0 → HasDerivAt Real.log x⁻¹ x) :=
  ⟨(Real.log_abs x).symm,Real.log_zero,Real.log_one,Real.contDiffAt_log,Real.hasDerivAt_log⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem determinants (A B : Matrix ι ι ℝ) :
    (A*B).det = A.det * B.det ∧ Aᵀ.det = A.det ∧
    ∀ (j : ι) (u v : ι → ℝ) (s : ℝ),
      (A.updateCol j (u+v)).det = (A.updateCol j u).det + (A.updateCol j v).det ∧
      (A.updateCol j (s • u)).det = s * (A.updateCol j u).det :=
  ⟨Matrix.det_mul _ _,Matrix.det_transpose _,fun j u v s =>
    ⟨Matrix.det_updateCol_add A j u v,Matrix.det_updateCol_smul A j s u⟩⟩

theorem positive_determinant {A : Matrix ι ι ℝ} (ha : A.IsSymm)
    (hp : ∀ v : ι → ℝ, v ≠ 0 → 0 < v ⬝ᵥ A *ᵥ v) : 0 < A.det :=
  (Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr ha)
    (fun v hv => by rw [star_trivial]; exact hp v hv)).det_pos

end Calculus

section Limits
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem simple_approximation (f : X → ℝ≥0∞) :
    (∀ n, Measurable (SimpleFunc.eapprox f n)) ∧ Monotone (SimpleFunc.eapprox f) ∧
      (Measurable f → ∀ x, (⨆ n, SimpleFunc.eapprox f n x) = f x) :=
  ⟨fun _ => SimpleFunc.measurable _,SimpleFunc.monotone_eapprox _,SimpleFunc.iSup_eapprox_apply⟩

theorem countable_integral {ι : Type*} [Countable ι] {f : ι → X → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) μ) :
    (∫⁻ x, ∑' i, f i x ∂μ) = ∑' i, ∫⁻ x, f i x ∂μ := lintegral_tsum hf

theorem measurable_scalars (μ : Measure X) :
    (∀ f : X → ℝ, Measurable f → AEStronglyMeasurable f μ) ∧
      ∀ f : X → ℂ, Measurable f → AEStronglyMeasurable f μ :=
  ⟨fun _ hf => hf.aestronglyMeasurable, fun _ hf => hf.aestronglyMeasurable⟩

theorem exponential_decay (k : ℕ∞ω) (j : ℕ) :
    ContDiff ℝ k Real.exp ∧ Tendsto (fun r : ℝ => r ^ j * Real.exp (-r)) atTop (𝓝 0) :=
  ⟨Real.contDiff_exp,Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j⟩

theorem lindelof {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] (S : Set Y) :
    IsLindelof S := HereditarilyLindelofSpace.isLindelof S

end Limits

end Curvature.Coarea
