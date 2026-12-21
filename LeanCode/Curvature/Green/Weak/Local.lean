import Curvature.Green.Weak.Basic

/-!
# Local coordinate integrability of manifold representatives

For `st:green:conventions` (3), a compact subset of a coordinate
domain has compact inverse image in the manifold. First pull back
the indicator of this compact patch, then estimate each component of
a covector in the chart by its metric length.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green

open Harmonic (X volumeMeasure)

local notation "I" => 𝓘(ℝ,X)

section Local

variable {N E : Type*} [TopologicalSpace N] [MeasurableSpace N]
    [NormedAddCommGroup E] {μ : Measure N} {O U : Set N} {f : N → E} {p r : ℝ≥0∞}

theorem LocalLp.mono (h : LocalLp μ O p f) (hs : U ⊆ O) : LocalLp μ U p f :=
  fun K hK => h K (hK.trans hs)

theorem LocalLp.of_memLp (h : MemLp f p μ) : LocalLp μ O p f :=
  fun _ _ _ => h.restrict _

theorem LocalLp.mono_exponent [IsLocallyFiniteMeasure μ] (h : LocalLp μ O p f)
    (hr : r ≤ p) : LocalLp μ O r f := by
  intro K hK hk
  letI : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  exact (h K hK hk).mono_exponent hr

theorem localLp_one_iff [LocallyCompactSpace N] (ho : IsOpen O) :
    LocalLp μ O 1 f ↔ LocallyIntegrableOn f O μ := by
  rw [locallyIntegrableOn_iff ho.isLocallyClosed]
  simp only [LocalLp,memLp_one_iff_integrable,IntegrableOn]

end Local

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {O U : Set M} {p r : ℝ≥0∞} {q : Covector M} {χ : OpenPartialHomeomorph M X}

theorem LocalLp.chart {E : Type*} [NormedAddCommGroup E] {f : M → E}
    (h : LocalLp (volumeMeasure hg) O p f) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hs : χ.source ⊆ O) : LocalLp volume χ.target p (f ∘ χ.symm) := by
  intro K hK hk
  let L := χ.symm '' K
  have hc : IsCompact L := hk.image_of_continuousOn (χ.continuousOn_symm.mono hK)
  have hl : L ⊆ O := image_subset_iff.mpr fun _ hy => hs (χ.map_target (hK hy))
  have hm := (memLp_indicator_iff_restrict hc.measurableSet).mpr (h L hl hc)
  obtain ⟨_,_,hb⟩ := Hilbert.ManifoldEnergy.chart_lp_bound (E := E) hg hχ hk hK
  refine (hb hm).1.ae_eq ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with y hy
  exact indicator_of_mem (show χ.symm y ∈ L from mem_image_of_mem χ.symm hy) _

namespace CovectorLocalLp

variable (h : CovectorLocalLp hg O p q)

include h

omit [T2Space M] in
theorem mono (hs : U ⊆ O) : CovectorLocalLp hg U p q :=
  ⟨h.length.mono hs,fun χ hχ hU => h.measurable χ hχ (hU.trans hs)⟩

omit [T2Space M] in
theorem mono_exponent (hr : r ≤ p) : CovectorLocalLp hg O r q := by
  letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
    (hg.toSmoothMetric.volumeMeasure_properties _).1
  exact ⟨h.length.mono_exponent hr,h.measurable⟩

theorem chart (hχ : χ ∈ maximalAtlas I ∞ M) (hs : χ.source ⊆ O) (i : Fin 3) :
    LocalLp volume χ.target p (fun y => entries χ q y i) := by
  intro K hK hk
  have hc := hk.image_of_continuousOn (χ.continuousOn_symm.mono hK)
  have hl : χ.symm '' K ⊆ χ.source :=
    image_subset_iff.mpr fun _ hy => χ.map_target (hK hy)
  obtain ⟨Λ,hΛ⟩ := Comparison.of_compact hg hχ hc hl
  have hm := h.length.chart hχ hs K hK hk
  refine hm.of_le_mul (c := Real.sqrt Λ)
    ((h.measurable χ hχ hs i).mono_measure (Measure.restrict_mono hK le_rfl)) ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with y hy
  have hy' : y ∈ χ '' (χ.symm '' K) :=
    ⟨χ.symm y,mem_image_of_mem χ.symm hy,χ.right_inv (hK hy)⟩
  have he := (hΛ.covector hg hχ hy' q).1
  have hb := (inv_mul_le_iff₀ hΛ.positive).mp he
  have hl' : 0 ≤ covectorLength g q (χ.symm y) := Real.sqrt_nonneg _
  rw [Function.comp_apply,Real.norm_of_nonneg hl']
  apply (PiLp.norm_apply_le (entries χ q y) i).trans
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hl')
  rwa [mul_pow,Real.sq_sqrt hΛ.positive.le]

end CovectorLocalLp

end Curvature.Green
