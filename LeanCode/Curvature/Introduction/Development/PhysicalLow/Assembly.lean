import Curvature.Introduction.Development.PhysicalLow.Lapse
import Curvature.Introduction.Development.PhysicalLow.Intrinsic
import Curvature.Green.Acceleration.Bounds

/-!
# Leaf data, normalization and the low window estimates

For `st:a2-physical-low:packet`, assemble the complete connected
leaf, all the constraints, the intrinsic estimate and the pointwise
range of the lapse. The last step converts a pointwise logarithmic
gradient estimate to the essential bound used by a controlled window.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X volumeMeasure)
open Temporal (Leaf)
open Green.Acceleration (length_eq upper both_bounds)

local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) {U : Set J} {K v A : ℝ}

attribute [local instance] Temporal.Space.leaf_countable

theorem leafLapse_upper (he : D.AsymptoticallyFlat) (s : J) :
    ∀ p, d.leafLapse s p ≤ 1 := by
  letI : NoncompactSpace (Leaf J.toDomain t s) := d.leaf_noncompact he s
  letI : ConnectedSpace (Leaf J.toDomain t s) := (d.datum s).connected
  exact upper (d.space.slab.slice_metric s) ((d.maximal_vacuum s).k_smooth Initial.basis)
    (d.lapse_smooth s) (d.leafLapse_positive s) (d.leaf_laplacian s) (d.asymptotic s)

omit [MeasurableSpace M] [BorelSpace M] in
theorem logGradientLength_eq (s : J) :
    d.logGradientLength s =
      (d.space.slab.slice_metric s).differentialNorm (Real.log ∘ d.leafLapse s) :=
  funext fun p => length_eq (d.space.slab.slice_metric s) (Real.log ∘ d.leafLapse s) p

theorem physical_low_data (he : D.AsymptoticallyFlat)
    (ha : d.Admissible ∨ ∀ s ∈ U, eLpNorm (d.secondLength s) 2 (d.volume s) < ⊤)
    (h : d.Provisional K v U) (s : J) (hs : s ∈ U) :
    ConnectedSpace (Leaf J.toDomain t s) ∧ NoncompactSpace (Leaf J.toDomain t s) ∧
    (d.space.slab.slice_metric s).LengthComplete ∧
    Initial.Constraints (d.space.slab.slice_metric s) (d.space.spacelike s).k ∧
    MemLp (d.secondLength s) 2 (d.volume s) ∧ d.lowOrder s ≤ ENNReal.ofReal (11*K) ∧
    ∀ p, d.leafLapse s p ∈ Ioc (0:ℝ) 1 := by
  have hk := d.second_finite ha s hs
  exact ⟨(d.datum s).connected, d.leaf_noncompact he s, d.complete s, d.leaf_constraints s,
    ⟨(d.maximal_vacuum s).continuous_kLength.aestronglyMeasurable, hk⟩,
    d.lowOrder_bound h s hs hk, fun p => ⟨d.leafLapse_positive s p, d.leafLapse_upper he s p⟩⟩

/-- Conversion of the pointwise logarithmic estimate, with the same
constant and the same induced Borel volume, also on singleton windows. -/
theorem physical_low_of_gradient (he : D.AsymptoticallyFlat)
    (hn : U.Nonempty) (hc : IsCompact U) (hi : U.OrdConnected)
    (ha : d.Admissible ∨ ∀ s ∈ U, eLpNorm (d.secondLength s) 2 (d.volume s) < ⊤)
    (h : d.Provisional K v U) (hA : 0 ≤ A)
    (hb : ∀ s ∈ U, ∀ p,
      (d.space.slab.slice_metric s).differentialNorm (Real.log ∘ d.leafLapse s) p ≤ A) :
    d.Controlled K v A U := by
  refine ⟨hn, hc, hi, h, hA, fun s hs => d.lowOrder_bound h s hs (d.second_finite ha s hs),
    fun s _ => d.leafLapse_upper he s, ?_⟩
  intro s hs
  rw [d.logGradientLength_eq]
  exact (both_bounds (d.space.slab.slice_metric s) (d.lapse_smooth s)
    (d.leafLapse_positive s) (d.leafLapse_upper he s) (hb s hs)).1

end Curvature.Development
