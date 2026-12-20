import Curvature.Geometry.MetricDefinitions.Parallel
import Curvature.Optical.Flow.Parameter

/-!
# Smooth dependence of parallel coefficients on the labels of curves

For Lemma 75.7 (`st:fm109-2:frames`) use the same connection equation on
each chart. Its coefficient and prescribed initial vector can vary
smoothly with a label on a finite-dimensional parameter manifold.
-/

open Filter Set Curvature.Optical
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Parallel

variable {F H P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [TopologicalSpace P] [ChartedSpace H P] [IsManifold 𝓘(ℝ, H) ∞ P]

local notation "I" => 𝓘(ℝ, H)
local notation "J" => 𝓘(ℝ, F)

theorem linear_family {O : Set (ℝ × P)} {A : ℝ × P → F →L[ℝ] F} {x : P → F}
    (ho : IsOpen O) (hA : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, F →L[ℝ] F) ∞ A O)
    (hx : ContMDiff I J ∞ x) {s : ℝ} {l : P} (hs : (s, l) ∈ O) :
    ∃ (W : Set (ℝ × P)) (u : ℝ × P → F), IsOpen W ∧ (s, l) ∈ W ∧ W ⊆ O ∧
      ContMDiffOn (𝓘(ℝ).prod I) J ∞ u W ∧
      (∀ a, (s, a) ∈ W → u (s, a) = x a) ∧
      ∀ t a, (t, a) ∈ W → HasDerivAt (fun r => u (r, a)) (-(A (t, a) (u (t, a)))) t := by
  let D := {p : ℝ × F × P | (p.1, p.2.2) ∈ O}
  let V (p : ℝ × F × P) := -(A (p.1, p.2.2) p.2.1)
  have hD : IsOpen D :=
    ho.preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hV : ContMDiffOn (𝓘(ℝ).prod ((J).prod I)) J ∞ V D := by
    have hc : ContMDiff (𝓘(ℝ).prod ((J).prod I)) (𝓘(ℝ).prod I) ∞
        (fun p : ℝ × F × P => (p.1, p.2.2)) :=
      contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)
    exact ((hA.comp hc.contMDiffOn Subset.rfl).clm_apply
      (contMDiff_fst.comp contMDiff_snd).contMDiffOn).neg
  let a (p : ℝ × P) := (p.1, s, x p.2, p.2)
  let W := a ⁻¹' parameterDomain D V
  have ha : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod (𝓘(ℝ).prod ((J).prod I))) ∞ a :=
    contMDiff_fst.prodMk (contMDiff_const.prodMk ((hx.comp contMDiff_snd).prodMk contMDiff_snd))
  have hi {t : ℝ} {k : P} (h : (t, k) ∈ W) :
      (s, x k, k) ∈ D := initial_mem (U := parameterSection D k) (V := parameterField V k)
        (t := t) (s := s) (a := x k) h
  obtain ⟨hw, hu⟩ := parameter_flow hD hV
  refine ⟨W, parameterFlow D V ∘ a, hw.preimage ha.continuous,
    (parameter_maximal_solution hD hV (a := x l) hs).2.2.initial.1, ?_,
    hu.comp ha.contMDiffOn Subset.rfl, ?_, ?_⟩
  · rintro ⟨t, k⟩ ht
    exact (parameter_maximal_solution hD hV (hi ht)).2.2.solution.graph t ht
  · intro k ht
    exact (parameter_maximal_solution hD hV (hi ht)).2.2.initial.2
  · intro t k ht
    obtain ⟨htm, _, hm⟩ := parameter_maximal_solution hD hV (hi ht)
    exact (hm.solution.hasDerivWithinAt t ht).hasDerivAt (htm.mem_nhds ht)

end Curvature.Parallel
