import Curvature.Weighted.Elliptic.Operator.Basic
import Curvature.Weighted.Elliptic.Operator.Trace
import Curvature.Weighted.Elliptic.Operator.LocalSquare

/-!
# Gluing the local Jacobi expressions

A countable chart selection is sufficient to glue representatives
in `st:weighted-elliptic-b:energy`(3). The expression agrees in
every smooth chart on its whole domain up to a null set. The choice
of partition is immaterial.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic
open Sobolev (axis)
open Harmonic (metricMatrix volumeMeasure)
local notation "I" => 𝓘(ℝ,X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {u V : M → ℝ} {c d : OpenPartialHomeomorph M X}

theorem operator_transition (hg : IsRiemannian I g) (V : M → ℝ) (hu : LocalScalar 2 u)
    (hc : c ∈ maximalAtlas I ∞ M) (hd : d ∈ maximalAtlas I ∞ M) :
    let P := c.symm.trans d
    Operator.localJ g V u c =ᵐ[volume.restrict P.source] Operator.localJ g V u d ∘ P := by
  intro P
  filter_upwards [ae_restrict_mem P.open_source.measurableSet,
    Operator.laplace_transition hg hu hc hd] with x hx he
  have ha : d.symm (P x) = c.symm x := d.left_inv (show c.symm x ∈ d.source from hx.2)
  change Geometric.laplace (target c) (metricMatrix c g) (u ∘ c.symm) x =
    Geometric.laplace (target d) (metricMatrix d g) (u ∘ d.symm) (P x) at he
  simp only [Operator.localJ,Geometric.operator,Function.comp_apply,he,ha]

variable [SecondCountableTopology M]

omit [IsManifold I ∞ M] in
private theorem choose_centers (M : Type*) [TopologicalSpace M] [ChartedSpace X M]
    [SecondCountableTopology M] :
    ∃ a : M → M, (range a).Countable ∧ ∀ x, x ∈ (chartAt X (a x)).source := by
  obtain ⟨t,ht,he⟩ := isOpen_iUnion_countable (fun p : M => (chartAt X p).source)
    (fun p => (chartAt X p).open_source)
  have hc : ∀ x : M, ∃ p ∈ t, x ∈ (chartAt X p).source := by
    intro x
    obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp (he.symm ▸ (mem_iUnion.mpr ⟨x,mem_chart_source X x⟩ :
      x ∈ ⋃ p : M, (chartAt X p).source))
    exact ⟨p,hp,hx⟩
  choose a ha hu using hc
  exact ⟨a,ht.mono (range_subset_iff.mpr ha),hu⟩

/-- A representative of the scalar operator on the manifold.
Its a.e. class is characterized by `operator_chart`. -/
def operator (_hg : IsRiemannian I g) (V u : M → ℝ) (p : M) : ℝ :=
  let c := chartAt X ((choose_centers M).choose p)
  Operator.localJ g V u c (c p)

theorem operator_chart_any (hg : IsRiemannian I g) {V : M → ℝ} (hu : LocalScalar 2 u)
    (c : OpenPartialHomeomorph M X) (hc : c ∈ maximalAtlas I ∞ M) :
    operator hg V u ∘ c.symm =ᵐ[volume.restrict c.target] Operator.localJ g V u c := by
  let a := (choose_centers M).choose
  have ha := (choose_centers M).choose_spec
  letI : Countable (range a) := ha.1.to_subtype
  let d (i : range a) := chartAt X i.val
  have h (i : range a) : ∀ᵐ x ∂volume.restrict c.target,
      c.symm x ∈ (d i).source →
        Operator.localJ g V u c x = Operator.localJ g V u (d i) (d i (c.symm x)) := by
    let P := c.symm.trans (d i)
    have ht := operator_transition hg V hu hc (chart_mem_maximalAtlas i.val)
    rw [ae_restrict_iff' c.open_target.measurableSet]
    filter_upwards [(ae_restrict_iff' P.open_source.measurableSet).mp ht] with x hx hy hz
    exact hx ⟨hy,hz⟩
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact (hx ⟨a (c.symm x),mem_range_self _⟩ (ha.2 (c.symm x))).symm

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

theorem operator_in_chart (hg : IsRiemannian I g)
    (hV : Green.LocalLp (volumeMeasure hg) univ 2 V) (hu : LocalScalar 2 u)
    (c : OpenPartialHomeomorph M X) (hc : c ∈ maximalAtlas I ∞ M) :
    (operator hg V u ∘ c.symm =ᵐ[volume.restrict c.target] Operator.localJ g V u c) ∧
    LocalL2 (target c) (operator hg V u ∘ c.symm) := by
  have hv := (Operator.local_square_iff hg).mp hV c hc
  have he := operator_chart_any hg (V := V) hu c hc
  exact ⟨he,((Operator.chart_metric hg hc).operator_local hv (hu c hc)).congr he.symm⟩

theorem operator_chart (hg : IsRiemannian I g)
    (hV : Green.LocalLp (volumeMeasure hg) univ 2 V) (hu : LocalScalar 2 u)
    (c : OpenPartialHomeomorph M X) (hc : c ∈ maximalAtlas I ∞ M) :
    operator hg V u ∘ c.symm =ᵐ[volume.restrict c.target]
      Geometric.operator (target c) (metricMatrix c g) (V ∘ c.symm) (u ∘ c.symm) :=
  (operator_in_chart hg hV hu c hc).1

theorem operator_local (hg : IsRiemannian I g)
    (hV : Green.LocalLp (volumeMeasure hg) univ 2 V) (hu : LocalScalar 2 u) :
    Green.LocalLp (volumeMeasure hg) univ 2 (operator hg V u) :=
  (Operator.local_square_iff hg).mpr fun c hc => (operator_in_chart hg hV hu c hc).2

theorem potential_local (hg : IsRiemannian I g)
    (hV : Green.LocalLp (volumeMeasure hg) univ 2 V) (hu : LocalScalar 2 u) :
    Green.LocalLp (volumeMeasure hg) univ 2 (fun p => V p * u p) :=
  (Operator.local_square_iff hg).mpr fun c hc =>
    (hu c hc).potential_two ((Operator.local_square_iff hg).mp hV c hc)

end Curvature.Weighted.Elliptic
