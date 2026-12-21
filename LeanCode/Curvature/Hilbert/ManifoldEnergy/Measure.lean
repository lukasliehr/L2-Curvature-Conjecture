import Curvature.Harmonic.Chart
import Curvature.Measure.Coarea.FoliationChart.Bounds
import Curvature.Sobolev.LocalTools

/-!
# Local convergence and null sets for the manifold energy graph

For `st:hilbert-a:identification`, transport actual representatives
to a smooth chart. On a given compact subset the same lower density
bound works for the limit and every approximant. Null-set transfer
allows arbitrary predicates, with no Borel hypothesis on the predicate.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Hilbert.ManifoldEnergy

open Harmonic (volumeMeasure)
local notation "X" => Sobolev.Domain 3
local notation "I" => 𝓘(ℝ, X)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} {χ : OpenPartialHomeomorph M X}
    (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)

include hχ in
theorem ae_chart_iff {P : M → Prop} :
    (∀ᵐ x ∂(volumeMeasure hg).restrict χ.source, P x) ↔
      ∀ᵐ y ∂volume.restrict χ.target, P (χ.symm y) := by
  have he : χ '' ({x | ¬P x} ∩ χ.source) = {y | ¬P (χ.symm y)} ∩ χ.target := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
      exact ⟨by simpa only [mem_setOf_eq,χ.left_inv hx'] using hx,χ.map_source hx'⟩
    · rintro ⟨hy,hy'⟩
      exact ⟨χ.symm y,⟨hy,χ.map_target hy'⟩,χ.right_inv hy'⟩
  rw [ae_iff,ae_iff,Measure.restrict_apply' χ.open_source.measurableSet,
    Measure.restrict_apply' χ.open_target.measurableSet,← he]
  exact Coarea.chart_null_iff e hg hχ inter_subset_right

include hχ in
theorem ae_chart {P : M → Prop} (h : ∀ᵐ x ∂volumeMeasure hg, P x) :
    ∀ᵐ y ∂volume.restrict χ.target, P (χ.symm y) :=
  (ae_chart_iff hg hχ).mp (ae_restrict_of_ae h)

theorem ae_of_charts {P : M → Prop}
    (h : ∀ χ ∈ maximalAtlas I ∞ M, ∀ᵐ y ∂volume.restrict χ.target, P (χ.symm y)) :
    ∀ᵐ x ∂volumeMeasure hg, P x := by
  let S := fun p : M => (chartAt X p).source
  obtain ⟨t,ht,he⟩ := isOpen_iUnion_countable S (fun p => (chartAt X p).open_source)
  have hc : ⋃ p, S p = univ := iUnion_eq_univ_iff.mpr fun p => ⟨p,mem_chart_source X p⟩
  have hh (p : M) : ∀ᵐ x ∂(volumeMeasure hg).restrict (S p), P x :=
    (ae_chart_iff hg (chart_mem_maximalAtlas p)).mpr (h _ (chart_mem_maximalAtlas p))
  have h' := (ae_restrict_biUnion_iff S ht P).mpr (fun p _ => hh p)
  rwa [he,hc,Measure.restrict_univ] at h'

include hg hχ in
omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem chart_measure_bound {K : Set X} (hk : IsCompact K) (hs : K ⊆ χ.target) :
    ∃ c : ℝ, 0 < c ∧ volume.restrict K ≤
      ENNReal.ofReal c⁻¹ • Coarea.weightedVolume e hχ g := by
  obtain ⟨c,_,hc,_,hb⟩ := Coarea.chart_density_bounds e hg hχ hk hs
  have hl : ENNReal.ofReal c • volume.restrict K ≤ Coarea.weightedVolume e hχ g := by
    refine le_trans ?_ (Measure.restrict_le_self (s := K))
    rw [← withDensity_const,Coarea.weightedVolume,restrict_withDensity hk.measurableSet,
      Measure.restrict_restrict_of_subset hs]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    rw [Coarea.density_formula e hg hχ (hs hx)]
    exact ENNReal.ofReal_le_ofReal (hb x hx).1
  refine ⟨c,hc,?_⟩
  rw [ENNReal.ofReal_inv_of_pos hc]
  have h := smul_le_smul_left (ENNReal.ofReal c)⁻¹ hl
  rwa [← mul_smul,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne'
    ENNReal.ofReal_ne_top,one_smul] at h

variable {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {f : ℕ → M → E} {u : M → E}

include hχ in
theorem chart_pullback (hu : MemLp u p (volumeMeasure hg)) :
    MemLp (u ∘ χ.symm) p (Coarea.weightedVolume e hχ g) ∧
    eLpNorm (u ∘ χ.symm) p (Coarea.weightedVolume e hχ g) ≤
      eLpNorm u p (volumeMeasure hg) := by
  have hmap := Coarea.map_chart_symm e hg hχ
  have hm := Coarea.chart_symm_aemeasurable e hg hχ
  have hv : MemLp u p ((Coarea.weightedVolume e hχ g).map χ.symm) := by
    rw [hmap]
    exact hu.restrict _
  refine ⟨(memLp_map_measure_iff hv.1 hm).mp hv,?_⟩
  rw [← eLpNorm_map_measure hv.1 hm,hmap]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

include hg hχ in
/-- A fixed compact subset has one comparison constant for all
representatives and every exponent. -/
theorem chart_lp_bound {K : Set X} (hk : IsCompact K) (hs : K ⊆ χ.target) :
    ∃ c : ℝ, 0 < c ∧ ∀ {p : ℝ≥0∞} {u : M → E}, MemLp u p (volumeMeasure hg) →
      MemLp (u ∘ χ.symm) p (volume.restrict K) ∧
      eLpNorm (u ∘ χ.symm) p (volume.restrict K) ≤
        ENNReal.ofReal c⁻¹ ^ (1 / p).toReal * eLpNorm u p (volumeMeasure hg) := by
  obtain ⟨c,hc,hμ⟩ := chart_measure_bound hg hχ hk hs
  refine ⟨c,hc,fun {p u} hu => ?_⟩
  obtain ⟨hm,hb⟩ := chart_pullback hg hχ hu
  refine ⟨(hm.smul_measure ENNReal.ofReal_ne_top).mono_measure hμ,?_⟩
  exact (eLpNorm_mono_measure _ hμ).trans
    ((eLpNorm_smul_measure_le _ _ _ _).trans (mul_le_mul_right hb _))

include hχ in
theorem chart_localL2 (hp : 2 ≤ p) (hf : ∀ n, MemLp (f n) p (volumeMeasure hg))
    (hu : MemLp u p (volumeMeasure hg))
    (ht : Tendsto (fun n => eLpNorm (f n - u) p (volumeMeasure hg)) atTop (𝓝 0)) :
    Sobolev.TendstoLocalL2 ⟨χ.target,χ.open_target⟩ (fun n => f n ∘ χ.symm) atTop
      (u ∘ χ.symm) := by
  intro K hK hk
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  obtain ⟨c,_,hb⟩ := chart_lp_bound (E := E) hg hχ hk hK
  refine ⟨(hb hu).1.mono_exponent hp,?_⟩
  have he : 0 ≤ 1 / (2:ℝ≥0∞).toReal - 1 / p.toReal := by
    rw [one_div,one_div,← ENNReal.toReal_inv,← ENNReal.toReal_inv]
    exact sub_nonneg.mpr (ENNReal.toReal_mono (by simp) (ENNReal.inv_le_inv.mpr hp))
  have h₁ := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c⁻¹ ^ (1 / p).toReal) ht
    (.inr (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top))
  have h₂ := ENNReal.Tendsto.mul_const (b := volume K ^ (1 / (2:ℝ≥0∞).toReal - 1 / p.toReal))
    h₁ (.inr (ENNReal.rpow_ne_top_of_nonneg he hk.measure_lt_top.ne))
  rw [mul_zero,zero_mul] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
    (fun _ => zero_le) fun n => ?_
  obtain ⟨hm,hn⟩ := hb ((hf n).sub hu)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hm.1
  rw [Measure.restrict_apply_univ] at h
  exact h.trans (mul_le_mul_left hn _)

end Curvature.Hilbert.ManifoldEnergy
