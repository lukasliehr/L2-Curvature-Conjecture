import Curvature.Introduction.Development.Observer.Borel
import Curvature.Analysis.ExtendedNorm

/-!
# Integral formulas for the observer norms

Definition 137.41 (`st:zp-s208:observer-norms`). For every finite
real exponent at least one, embed the nonnegative power into the
extended reals before integration. At infinity take the essential
supremum. The pointwise fields themselves may have dependent fibres.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal.Space
open Harmonic (X)

private theorem power_size {N : Type*} [MeasurableSpace N] (μ : Measure N)
    (f : N → ℝ) (hf : ∀ p, 0 ≤ f p) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm f (ENNReal.ofReal q) μ =
      (∫⁻ p, ENNReal.ofReal (f p ^ q) ∂μ) ^ (1 / q) := by
  rw [Sequence.scalar_finite μ hq]
  simp_rw [abs_of_nonneg (hf _),ENNReal.ofReal_rpow_of_nonneg (hf _) (zero_le_one.trans hq)]

local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} {J : Time.Domain}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (h : Space I g J t) (s : J) {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ∀ p : Leaf J t s, Tensor (TangentSpace I p.val) 0 m}
    {U V : ∀ p : Leaf J t s, Tensor (TangentSpace S p) 0 m}

theorem observer_power {b : Basis ι ℝ E} (ha : AmbientBorel s b A) (q : ℝ) :
    Measurable fun p => ENNReal.ofReal (h.observerLength s A p ^ q) :=
  ((h.measurable_observerLength s ha).pow_const q).ennreal_ofReal

theorem spatial_power {b : Basis ι ℝ X} (hu : SpatialBorel s b U) (q : ℝ) :
    Measurable fun p => ENNReal.ofReal (h.spatialLength s U p ^ q) :=
  ((h.measurable_spatialLength s hu).pow_const q).ennreal_ofReal

theorem observerLp_finite (A : ∀ p : Leaf J t s, Tensor (TangentSpace I p.val) 0 m)
    {q : ℝ} (hq : 1 ≤ q) :
    h.observerLp s A (ENNReal.ofReal q) =
      (∫⁻ p, ENNReal.ofReal (h.observerLength s A p ^ q) ∂h.volume s) ^ (1 / q) :=
  power_size _ _ (fun _ => Real.sqrt_nonneg _) hq

theorem spatialLp_finite (U : ∀ p : Leaf J t s, Tensor (TangentSpace S p) 0 m)
    {q : ℝ} (hq : 1 ≤ q) :
    h.spatialLp s U (ENNReal.ofReal q) =
      (∫⁻ p, ENNReal.ofReal (h.spatialLength s U p ^ q) ∂h.volume s) ^ (1 / q) :=
  power_size _ _ (fun _ => Real.sqrt_nonneg _) hq

theorem observerLp_infty (A : ∀ p : Leaf J t s, Tensor (TangentSpace I p.val) 0 m) :
    h.observerLp s A ⊤ = essSup (fun p => ENNReal.ofReal (h.observerLength s A p)) (h.volume s) := by
  have hn (p) : 0 ≤ h.observerLength s A p := Real.sqrt_nonneg _
  rw [observerLp,Sequence.scalar_infty]
  simp_rw [abs_of_nonneg (hn _)]

theorem spatialLp_infty (U : ∀ p : Leaf J t s, Tensor (TangentSpace S p) 0 m) :
    h.spatialLp s U ⊤ = essSup (fun p => ENNReal.ofReal (h.spatialLength s U p)) (h.volume s) := by
  have hn (p) : 0 ≤ h.spatialLength s U p := Real.sqrt_nonneg _
  rw [spatialLp,Sequence.scalar_infty]
  simp_rw [abs_of_nonneg (hn _)]

theorem observerLp_congr (he : ∀ᵐ p ∂h.volume s, A p = B p) (q : ℝ≥0∞) :
    h.observerLp s A q = h.observerLp s B q := by
  apply eLpNorm_congr_ae
  filter_upwards [he] with p hp
  rw [observerLength,observerLength,hp]

theorem spatialLp_congr (he : ∀ᵐ p ∂h.volume s, U p = V p) (q : ℝ≥0∞) :
    h.spatialLp s U q = h.spatialLp s V q := by
  apply eLpNorm_congr_ae
  filter_upwards [he] with p hp
  rw [spatialLength,spatialLength,hp]

theorem observerSize_formula (j : ℕ) :
    h.observerSize s j =
      (∫⁻ p, ENNReal.ofReal (h.observerLength s (h.curvatureJet s j) p ^ 2) ∂h.volume s) ^
        (1/2:ℝ) := by
  simpa only [observerSize,observerLp,Nat.cast_ofNat,sq_abs] using
    Introduction.natural_size (h.volume s) (h.observerLength s (h.curvatureJet s j))
      (show (2:ℕ) ≠ 0 by decide)

theorem observerSize_real (j : ℕ) (hf : h.observerSize s j < ⊤) :
    ENNReal.ofReal (lpNorm (h.observerLength s (h.curvatureJet s j)) 2 (h.volume s)) =
      h.observerSize s j := by
  have hm := h.measurable_observerLength s (h.curvatureJet_borel s (finBasis ℝ E) j)
  rw [lpNorm,if_pos (hm.aestronglyMeasurable (μ := h.volume s))]
  exact ENNReal.ofReal_toReal hf.ne

end Curvature.Temporal.Space
