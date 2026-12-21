import Curvature.Measure.Coarea.Temporal.Complex

/-!
# Temporal density in adapted coordinates

`st:coarea:temporal-slab` and `st:coarea:temporal-density`.
The nonnegative identity is `TemporalSlab.coarea`; the equality of
measures is `TemporalSlab.dV_eq_withDensity`. Here the integral of a
complex function is first transferred to the integrated slice measure
by multiplying by the lapse and then disintegrated with convention C3.
-/

open Filter MeasureTheory Set Module Manifold TopologicalSpace
open scoped ENNReal Manifold Topology ContDiff
noncomputable section

namespace Curvature.Coarea.TemporalSlab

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
    [∀ r, SecondCountableTopology (P r)] {f : M → ℂ}

theorem coarea_complex (hf : Measurable f) (hi : Integrable f (h.dV a)) :
    let F (p) := lapse I g t p • f p
    MeasurableSet (finiteSections (h.slice b) F) ∧
    (∀ᵐ r ∂volume.restrict J.carrier, r ∈ finiteSections (h.slice b) F) ∧
    Measurable (sectionIntegral (h.slice b) F) ∧
    Integrable (sectionIntegral (h.slice b) F) (volume.restrict J.carrier) ∧
    (∫ p, f p ∂h.dV a) = ∫ r in J.carrier, sectionIntegral (h.slice b) F r := by
  intro F
  have hn := h.lapse_continuous.measurable.ennreal_ofReal
  have hlt : ∀ᵐ p ∂h.joint b, ENNReal.ofReal (lapse I g t p) < ⊤ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  have he (p) : (ENNReal.ofReal (lapse I g t p)).toReal = lapse I g t p :=
    ENNReal.toReal_ofReal (h.lapse_pos p).le
  rw [h.dV_eq_withDensity a b] at hi ⊢
  rw [integrable_withDensity_iff_integrable_smul' hn hlt] at hi
  rw [integral_withDensity_eq_integral_toReal_smul hn hlt]
  simp_rw [he] at hi ⊢
  have hF : Measurable F := h.lapse_continuous.measurable.smul hf
  exact complex_sections (fun _ => h.measurable_lintegral_slice b)
    (fun _ => h.lintegral_joint b) hF hi

end Curvature.Coarea.TemporalSlab
