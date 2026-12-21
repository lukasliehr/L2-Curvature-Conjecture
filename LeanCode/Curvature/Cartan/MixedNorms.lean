import Curvature.Cartan.MixedNorms.Sizes
import Curvature.Measure.Coarea.Temporal.Measures

/-!
# Mixed norms on a temporal slab

Definition 122.7 (`st:cartan-wave:slab`), item 4. A single Borel choice
gives every slice norm. Equivalent choices agree for almost every time
simultaneously for all exponents and both Lorentz conventions. No
pointwise assertion about changed data at an exceptional cap follows.
-/

open Filter MeasureTheory Set Module Manifold TopologicalSpace
open scoped ENNReal NNReal Manifold Topology ContDiff
noncomputable section

namespace Curvature.Coarea.TemporalSlab

open Cartan.Mixed

variable {E V H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : TemporalSlab (V := V) I g J t P j)
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a : OrthonormalBasis ι ℝ E) (b : OrthonormalBasis κ ℝ V)
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V]
    [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)] {m : M → ℝ≥0} {Ω : Set M}

theorem ae_slices {A : M → Prop} (hu : ∀ᵐ p ∂h.dV a, A p) :
    ∀ᵐ r ∂volume.restrict J.carrier, ∀ᵐ p ∂h.slice b r, A p := by
  refine Measure.ae_ae_of_ae_bind (h.measurable_slice b).aemeasurable ?_
  rw [ae_iff]
  exact (h.null_iff a b _).mp (ae_iff.mp hu)

theorem null_sections {N : Set M} (hn : h.dV a N = 0) :
    ∀ᵐ r ∂volume.restrict J.carrier, h.slice b r N = 0 := by
  have he : ∀ᵐ p ∂h.dV a, p ∉ N := by simpa [ae_iff] using hn
  simpa only [ae_iff,not_not,setOf_mem_eq] using h.ae_slices a b he

omit [MeasurableSpace E] [BorelSpace E] in
theorem measurable_size (S : Size) (hm : Measurable m) :
    Measurable (fun r => S.eval (h.slice b r) m) :=
  S.measurable (h.measurable_slice b) hm

omit [SecondCountableTopology M] [MeasurableSpace E] [BorelSpace E] in
theorem intrinsic_size (S : Size) (hm : Measurable m) (r : J) :
    S.eval (h.slice b r) m = S.eval (h.sliceVolume b r) (m ∘ j r) := by
  rw [h.slice_eq]
  exact S.map (h.embedding r).continuous.measurable hm

theorem versions_ae (A B : Version (h.dV a) Ω m) :
    ∀ᵐ r ∂volume.restrict J.carrier,
      A.masked =ᵐ[h.slice b r] B.masked ∧
        Lorentz.distribution (h.slice b r) A.masked = Lorentz.distribution (h.slice b r) B.masked ∧
        ∀ S : Size, S.eval (h.slice b r) A.masked = S.eval (h.slice b r) B.masked := by
  filter_upwards [h.ae_slices a b (A.masked_eq.symm.trans B.masked_eq)] with r hr
  exact ⟨hr,Lorentz.distribution_congr (hr.mono fun _ he => congrArg nnnorm he),
    fun S => S.congr hr⟩

def mixedSize (S : Size) (q : ℝ≥0∞) (A : Version (h.dV a) Ω m) : ℝ≥0∞ :=
  eLpNorm (fun r => S.eval (h.slice b r) A.masked) q (volume.restrict J.carrier)

theorem mixedSize_eq (A B : Version (h.dV a) Ω m) (S : Size) (q : ℝ≥0∞) :
    h.mixedSize a b S q A = h.mixedSize a b S q B :=
  eLpNorm_congr_ae ((h.versions_ae a b A B).mono fun _ he => he.2.2 S)

theorem localized (A : Version (h.dV a) Ω m) (S : Size) (r : J) :
    S.eval (h.slice b r) A.masked =
      S.eval (h.sliceVolume b r) ((j r ⁻¹' A.region).indicator (A.magnitude ∘ j r)) := by
  rw [h.intrinsic_size b S A.masked_measurable]
  congr 1

end Curvature.Coarea.TemporalSlab
