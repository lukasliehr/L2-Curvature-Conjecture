import Curvature.Introduction.Propagation.Graph.Density
import Curvature.Introduction.Propagation.Graph.Pointwise
import Curvature.Registration.Family.Caps.Transfer

/-!
# Observer integral on an isometric graph

Lemma `st:fe001-1:graph-observer`. First prove the bound on any
Borel part of a graph chart, then take the entire chart. The model
immersion need only be defined and smooth relatively near the patch.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature
open Harmonic (X)
open Registration.Scalar (Target)
open Sobolev (axis)
open Einstein (point)


open Temporal (Leaf inclusion)
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)

namespace Temporal.Space

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} {J : Time.Domain}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Space I g J t)

variable {Y : M → Target} {U : Set M} {G : Target → Chart.Form Target} {V : Set Target}
variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {f : X → ℝ} {D : Set X}

attribute [local instance] leaf_countable

private theorem observer_patch (s : J) {χ : OpenPartialHomeomorph (Leaf J t s) X}
    (hχ : χ ∈ maximalAtlas S ∞ (Leaf J t s))
    (hD : MeasurableSet D) (hs : D ⊆ χ.target) (j : ℕ) :
    (∫⁻ p in χ.symm '' D, ENNReal.ofReal (h.observerQ s j p) ∂h.volume s) =
      ∫⁻ x in D, ENNReal.ofReal (h.observerQ s j (χ.symm x)) *
        ENNReal.ofReal ((MetricCoordinates.fromAtlas hχ).density
          (EuclideanSpace.basisFun (Fin 3) ℝ) (inducedField S I (inclusion J t s) g) x) := by
  let c := MetricCoordinates.fromAtlas hχ
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let γ := inducedField S I (inclusion J t s) g
  let hg := (h.slab.slice_metric s).toSmoothMetric
  have hh := DensityChart.lintegral_patch (X := c.weighted b hg)
    (hg.volumeMeasure_restrict b c) (h.observerQ_borel s j)
    (Registration.Family.Caps.image_borel c hD hs)
    (show c.toFun '' D ⊆ c.target from
      (Registration.Family.Caps.image_eq c hs).le.trans inter_subset_left)
  change _ = ∫⁻ x in c.invFun '' (c.toFun '' D), ENNReal.ofReal
    (h.observerQ s j (c.toFun x)) * ENNReal.ofReal (c.density b γ x) at hh
  rw [Registration.Family.Caps.inverse_image c hs] at hh
  exact hh

theorem graph_observer_on (s : J) {χ : OpenPartialHomeomorph (Leaf J t s) X}
    (hχ : χ ∈ maximalAtlas S ∞ (Leaf J t s))
    (hD : MeasurableSet D) (hs : D ⊆ χ.target)
    (hU : IsOpen U) (hV : MapsTo (inclusion J t s) χ.source U)
    (hy : ContMDiffOn I D₄ ∞ Y U)
    (hG : Chart.IsMetricOn G V) (hm : MapsTo Y U V)
    (hi : ∀ p ∈ U, ∀ u v, g p u v = G (Y p) (mvfderiv I Y p u) (mvfderiv I Y p v))
    (hf : ContDiffOn ℝ ∞ f χ.target)
    (he : ∀ x ∈ χ.target, Y (χ.symm x).val = point (f x) x)
    (hb : ∀ x ∈ D, ‖fderiv ℝ f x‖ ≤ 1 ∧
      ‖mvfderiv I Y (χ.symm x).val (normal I g t (χ.symm x).val)‖ ≤ 2 ∧
      ‖G (Y (χ.symm x).val)‖ ≤ 8 ∧ ‖(G (Y (χ.symm x).val)).inverse‖ ≤ 8)
    (j : ℕ) :
    (∫⁻ p in χ.symm '' D, ENNReal.ofReal (h.observerQ s j p) ∂h.volume s) ≤
      ENNReal.ofReal (64^(j+5)) *
        ∫⁻ x in D, ENNReal.ofReal (Propagation.coordinateSq G j (point (f x) x)) := by
  rw [h.observer_patch s hχ hD hs j,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hD fun x hx => ?_
  obtain ⟨hd,ht,hB,hinv⟩ := hb x hx
  have hp : (χ.symm x).val ∈ U := hV (χ.map_target (hs hx))
  have hq := h.observerQ_coordinate s hU hy hG hm hi (χ.symm x) hp ht hinv j
  rw [he x (hs hx)] at hq
  have hρ := h.graph_density s hχ hU hV hy hi hf he (hs hx) hd hB
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hq) (ENNReal.ofReal_le_ofReal hρ)).trans ?_
  rw [ENNReal.ofReal_mul (by positivity),mul_right_comm,
    ← ENNReal.ofReal_mul (by positivity),← pow_succ,show 4+j+1 = j+5 by omega]

theorem graph_observer (s : J) {χ : OpenPartialHomeomorph (Leaf J t s) X}
    (hχ : χ ∈ maximalAtlas S ∞ (Leaf J t s))
    (hU : IsOpen U) (hV : MapsTo (inclusion J t s) χ.source U)
    (hy : ContMDiffOn I D₄ ∞ Y U)
    (hG : Chart.IsMetricOn G V) (hm : MapsTo Y U V)
    (hi : ∀ p ∈ U, ∀ u v, g p u v = G (Y p) (mvfderiv I Y p u) (mvfderiv I Y p v))
    (hf : ContDiffOn ℝ ∞ f χ.target)
    (he : ∀ x ∈ χ.target, Y (χ.symm x).val = point (f x) x)
    (hb : ∀ x ∈ χ.target, ‖fderiv ℝ f x‖ ≤ 1 ∧
      ‖mvfderiv I Y (χ.symm x).val (normal I g t (χ.symm x).val)‖ ≤ 2 ∧
      ‖G (Y (χ.symm x).val)‖ ≤ 8 ∧ ‖(G (Y (χ.symm x).val)).inverse‖ ≤ 8)
    (j : ℕ) :
    (∫⁻ p in χ.source, ENNReal.ofReal (h.observerQ s j p) ∂h.volume s) ≤
      ENNReal.ofReal (64^(j+5)) *
        ∫⁻ x in χ.target, ENNReal.ofReal (Propagation.coordinateSq G j (point (f x) x)) := by
  have h' := h.graph_observer_on s hχ χ.open_target.measurableSet Subset.rfl
    hU hV hy hG hm hi hf he hb j
  rwa [show χ.symm '' χ.target = χ.source from χ.symm.image_source_eq_target] at h'

end Temporal.Space
end Curvature
