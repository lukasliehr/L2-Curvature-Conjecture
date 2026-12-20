import Curvature.Measure.Completion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Product volume in Euclidean coordinates

Part 1, Lemma 4.14 (`st:fm004-1:product-volume`), coordinate claims.
`EuclideanSpace.finAddEquivProd` splits ordered coordinates into two blocks.
The induced map to an ordinary pair preserves volume because the intermediate
Hilbert product does. Use `measurePreserving_completion` for the completions.
-/

open MeasureTheory Set

namespace Curvature

/-- Splitting a Euclidean vector into two ordered blocks preserves volume. -/
theorem measurePreserving_finAddEquivProd (a b : ℕ) :
    MeasurePreserving (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := a) (m := b))
      volume (volume.prod volume) := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finSumFinEquiv (m := a) (n := b)).symm
  let s := PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Fin a ⊕ Fin b ↦ ℝ)
  exact (WithLp.volume_preserving_ofLp _ _).comp (s.measurePreserving.comp e.measurePreserving)

/-- The inverse, concatenation of the two blocks, preserves product volume. -/
theorem measurePreserving_concat (a b : ℕ) :
    MeasurePreserving (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := a) (m := b)).symm
      (volume.prod volume) volume :=
  MeasurePreserving.symm
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := a) (m := b)).toHomeomorph.toMeasurableEquiv
    (measurePreserving_finAddEquivProd a b)

/-- Concatenation preserves the order of the first block. -/
theorem concat_castAdd {a b : ℕ} (x : EuclideanSpace ℝ (Fin a))
    (y : EuclideanSpace ℝ (Fin b)) (i : Fin a) :
    (EuclideanSpace.finAddEquivProd.symm (x, y)) (Fin.castAdd b i) = x i :=
  congrArg (fun z : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) ↦ z.1 i)
    (EuclideanSpace.finAddEquivProd.apply_symm_apply (x, y))

/-- Concatenation preserves the order of the second block. -/
theorem concat_natAdd {a b : ℕ} (x : EuclideanSpace ℝ (Fin a))
    (y : EuclideanSpace ℝ (Fin b)) (i : Fin b) :
    (EuclideanSpace.finAddEquivProd.symm (x, y)) (Fin.natAdd a i) = y i :=
  congrArg (fun z : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) ↦ z.2 i)
    (EuclideanSpace.finAddEquivProd.apply_symm_apply (x, y))

/-- A time followed by `b` spatial coordinates, with the time coordinate
identified isometrically with a one-coordinate vector. -/
noncomputable def prependTime (b : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin b)) ≃L[ℝ] EuclideanSpace ℝ (Fin (1 + b)) :=
  ((OrthonormalBasis.singleton (Fin 1) ℝ).repr.toContinuousLinearEquiv.prodCongr
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin b)))).trans
      EuclideanSpace.finAddEquivProd.symm

/-- The first coordinate is the time variable. -/
theorem prependTime_first {b : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin b)) :
    prependTime b (t, x) (Fin.castAdd b (0 : Fin 1)) = t :=
  (concat_castAdd ((OrthonormalBasis.singleton (Fin 1) ℝ).repr t) x 0).trans
    (OrthonormalBasis.singleton_repr _ _)

/-- Joint time-space volume factors into ordinary Lebesgue measures. -/
theorem measurePreserving_prependTime (b : ℕ) :
    MeasurePreserving (prependTime b) (volume.prod volume) volume :=
  (measurePreserving_concat 1 b).comp
    ((OrthonormalBasis.singleton (Fin 1) ℝ).repr.measurePreserving.prod
      (MeasurePreserving.id volume))

/-- The restriction on the time coordinate amounts to restricting the
first factor of the product. Measurable embeddings even allow arbitrary `I`. -/
theorem measurePreserving_prependTime_restrict (b : ℕ) (I : Set ℝ) :
    MeasurePreserving (prependTime b) ((volume.restrict I).prod volume)
      (volume.restrict (prependTime b '' (I ×ˢ univ))) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  exact (measurePreserving_prependTime b).restrict_image_emb
    (prependTime b).toHomeomorph.measurableEmbedding _

/-- A Lebesgue-null time set contributes no product measure, even if the
entire spatial factor has infinite measure. -/
theorem restrict_time_prod_eq_zero {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {I : Set ℝ} (hI : volume I = 0) : (volume.restrict I).prod ν = 0 := by
  rw [Measure.restrict_eq_zero.mpr hI, Measure.zero_prod]

/-- In particular, a singleton time window carries zero product volume. -/
theorem restrict_time_singleton_prod_eq_zero {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (t : ℝ) : (volume.restrict {t}).prod ν = 0 :=
  restrict_time_prod_eq_zero ν Real.volume_singleton

end Curvature
