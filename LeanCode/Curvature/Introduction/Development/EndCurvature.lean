import Curvature.Introduction.Development.EndCurvature.Geometric
import Curvature.Introduction.Development.EndCurvature.Weighted
import Curvature.Introduction.Development.EndCurvature.Transfer
import Curvature.Introduction.Development.Setting

/-!
# Curvature and second form on uniform ends

Lemma `st:fd208-1:end-curvature`. The two bounds on the actual
leaves share the same radius and constant throughout the window.
The hypotheses use only the specified atlas and the normalized
development. No additional smoothness in the time variable is needed.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Development
open Harmonic (X metricMatrix)
open Temporal (Leaf)
open Green (endTail)
open RicciCoordinates (Mat)
open Extension.Ball.Density (D₁)
open Weighted (exterior vol)
open EndCurvature

universe m

local instance innerEndCurvature : InnerProductSpace ℝ (Mat 3) := Harmonic.InteriorHessian.frobeniusInner 3

local notation "S" => 𝓘(ℝ,X)
variable {E H : Type*} {M : Type m} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) {U B : Set J} {A : d.space.EndAtlas U}

/-- The clock orientation and maximal trace give the exact vacuum
hypersurface used in the pointwise curvature bound, including at a cap. -/
theorem maximal_vacuum (s : J) :
    DivCurl.MaximalVacuum (E := X) g (Temporal.inclusion J.toDomain t s)
      (fun p => normal I g t p.val) d.space.slab.orientation := by
  let L := d.space.spacelike s
  refine ⟨L.spatial_dim, L.ambient_dim, L.atlas, L.ambient, d.vacuum, L.embedding, L.smooth,
    L.positive, L.normal_smooth, L.unit, L.normal, L.future, ?_⟩
  intro p b hb
  have ht := d.maximal s p
  rw [Initial.trace_components _ _ b, Initial.inverseGram] at ht
  have he : (Matrix.of fun i j => (d.space.slab.slice_metric s).flat p (b i) (b j)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hb i j
  rw [he, Matrix.inv_eq_left_inv (Matrix.one_mul _)] at ht
  simpa only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] using! ht

variable [MeasurableSpace M] [BorelSpace M]

local instance countable_end_level (s : J) : SecondCountableTopology (Leaf J.toDomain t s) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

theorem end_curvature (w : A.WeightedContinuous) (hb : B ⊆ U) (hc : IsCompact B) :
    ∃ r C : ℝ, 2 ≤ r ∧ 0 ≤ C ∧ ∀ s : B, ∀ R ≥ r,
      let V := endTail (A.slice (Set.inclusion hb s)).chart (2 * R)
      eLpNorm (d.curvatureLength s.val) 2 ((d.volume s.val).restrict V) ≤ ENNReal.ofReal (C / R) ∧
      eLpNorm (d.secondLength s.val) 2 ((d.volume s.val).restrict V) ≤ ENNReal.ofReal C := by
  obtain ⟨L, hL, hnorm, hmetric⟩ := w.window_metric hb hc
  obtain ⟨r, hr, hcomp⟩ := hmetric (1/4) (by norm_num) (by norm_num)
  obtain ⟨P, hP, hpoly⟩ := geometric_bound.{m} (o := d.space.slab.orientation)
  obtain ⟨D₀, hD, htail⟩ := tail_cost (E := Sobolev.Gradient 3 (Mat 3)) (F := Mat 3)
    (by positivity : 0 ≤ 2 * L)
  let C₁ := volumeFactor * (P * D₀)
  let C₂ := volumeFactor * (lengthFactor 2 * (2 * L))
  have hv := volumeFactor_pos
  have hC₁ : 0 ≤ C₁ := by unfold C₁; positivity
  refine ⟨r, max C₁ C₂, hr, hC₁.trans (le_max_left _ _), ?_⟩
  intro s R hR V
  have hp : 0 < R := by linarith
  let s' := Set.inclusion hb s
  let c := A.slice s'
  let ψ := tailChart c R
  let h := d.maximal_vacuum s.val
  let G := metricMatrix c.chart (inducedField S I (Temporal.inclusion J.toDomain t s.val) g)
  let K := metricMatrix c.chart h.k
  have hs := (chart_data h.spatial c.atlas (h.k_smooth Initial.basis)).second
  obtain ⟨hG, hK⟩ := chart_energy c h.spatial hs (w.metric s') (w.second s') hL (hnorm s)
  obtain ⟨ha, ht, he⟩ := tail_properties c hr hR (hcomp s)
  constructor
  · have hb' := htail hG hK R (hr.trans hR)
    have hbound (x : X) (hx : x ∈ ψ.target) :
        ‖d.curvatureLength s.val (ψ.symm x)‖ ≤ P * ‖cost (D₁ G) K x‖ := by
      rw [Real.norm_of_nonneg (show 0 ≤ d.curvatureLength s.val (ψ.symm x) from Real.sqrt_nonneg _),
        Real.norm_of_nonneg (cost_nonneg _ _ _)]
      exact hpoly h ψ ha he x hx
    refine (transfer h.spatial ha ht he hP hbound hb').trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_max_left C₁ C₂) hp.le
  · have hh : eLpNorm K 2 (vol (exterior (2 * R))) ≤ ENNReal.ofReal (2 * L) :=
      (eLpNorm_mono_measure _ (Measure.restrict_mono_set _
        (show (exterior (2 * R) : Set X) ⊆ exterior 1 from
          fun _ hx => lt_trans (by linarith : 1 < 2 * R) hx))).trans hK.value
    have hbound (x : X) (hx : x ∈ ψ.target) :
        ‖d.secondLength s.val (ψ.symm x)‖ ≤ lengthFactor 2 * ‖K x‖ := by
      rw [Real.norm_of_nonneg (show 0 ≤ d.secondLength s.val (ψ.symm x) from Real.sqrt_nonneg _)]
      exact second_bound h ha he hx
    exact (transfer h.spatial ha ht he (lengthFactor_nonneg _) hbound hh).trans
      (ENNReal.ofReal_le_ofReal (le_max_right C₁ C₂))

end Curvature.Development
