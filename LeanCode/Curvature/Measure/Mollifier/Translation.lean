import Curvature.Sobolev.OpenTests
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Density of tests and continuity of translations

Part 1, Lemma 4.19 (`sc:fourier:density`), parts (a) and (b).
Continuity of pullback in Lᵖ applies to the jointly continuous
translation family. We transfer the estimate back to the original
a.e. representative using invariance of Lebesgue measure.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Distributions

namespace Curvature.Sobolev

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] {p : ℝ≥0∞} {f : V → E}

/-- Every positive real tolerance admits a smooth compact test function. -/
theorem exists_test_approximation [NormedSpace ℝ E] (hp : 1 ≤ p) (hpt : p < ⊤)
    (hf : MemLp f p volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓓(⊤, E), eLpNorm (⇑φ - f) p volume < ENNReal.ofReal ε := by
  obtain ⟨g, hg, hs, he⟩ := hf.exist_eLpNorm_sub_le hpt.ne hp (half_pos hε)
  refine ⟨⟨g, hs, hg, subset_univ _⟩, ?_⟩
  rw [eLpNorm_sub_comm]
  exact he.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))

theorem tendsto_translate (hp : 1 ≤ p) (hpt : p < ⊤) (hf : MemLp f p volume) :
    Tendsto (fun y ↦ eLpNorm ((fun x ↦ f (x-y)) - f) p volume) (𝓝 0) (𝓝 0) := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  let tr := (⟨fun z : V × V ↦ z.2 - z.1, by fun_prop⟩ : C(V × V, V)).curry
  have hm (y) : MeasurePreserving (tr y) volume volume :=
    measurePreserving_sub_right volume y
  let g := hf.toLp f
  let T := fun y ↦ Lp.compMeasurePreserving (tr y) (hm y) g
  have ht : Continuous T :=
    (continuous_const (y := g)).compMeasurePreservingLp tr.continuous hm hpt.ne
  have he (y) : edist (T y) g = eLpNorm ((fun x ↦ f (x-y)) - f) p volume := by
    rw [Lp.edist_def]
    have h₁ := (Lp.coeFn_compMeasurePreserving g (hm y)).trans
      ((hm y).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
    exact eLpNorm_congr_ae (h₁.sub hf.coeFn_toLp)
  have he₀ : edist (T 0) g = 0 := by simp [he]
  have h := (ht.edist (continuous_const (y := g))).tendsto 0
  simp only [he₀] at h
  exact h.congr he

end Curvature.Sobolev
