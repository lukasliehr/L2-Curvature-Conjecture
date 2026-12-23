import Curvature.Coulomb.Restart.Bochner
import Curvature.Coulomb.Window.ValueMaps

/-!
# The Hessian bound for functions with values in a Euclidean space

For Proposition `st:coulomb-restart:inverse-prop`. The components of a field in an orthonormal
basis of the values satisfy Parseval's identity, pointwise and in `L²`. The scalar Hessian bound
of Lemma `st:coulomb-restart:bochner-lemma` for all components and the triangle inequality in the
Euclidean space of components give the bound for vector values.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Coulomb

open DivCurl (frame_nonempty)
open Harmonic (X volumeMeasure)

local notation "I" => 𝓘(ℝ, X)

/-- The square of the norm in `L²` as an integral. -/
theorem norm_sq_integral {M E : Type*} [MeasurableSpace M] {μ : Measure M} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : M → E} (hu : MemLp u 2 μ) :
    (eLpNorm u 2 μ).toReal ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [← Lp.norm_toLp _ hu, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

section Parseval

variable {M V : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {g : BilinearField I M}
    (hg : IsRiemannian I g) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {i : ℕ}

/-- Parseval's identity for the components of a field. -/
theorem length_components (U : Field M V i) (x : M) :
    ∑ k, length hg (mapValues (innerSL ℝ (b k)) U) x ^ 2 = length hg U x ^ 2 := by
  obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) x
  rw [length, Sequence.Bundle.length_sq hg e.property]
  have hk (k : ι) : length hg (mapValues (innerSL ℝ (b k)) U) x ^ 2 =
      ∑ a : Fin i → Spatial, ‖⟪b k, U x (e.val ∘ a)⟫‖ ^ 2 := by
    rw [length, Sequence.Bundle.length_sq hg e.property]
    rfl
  simp only [hk]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => b.sum_sq_norm_inner_right _

theorem traceForm_mapValues {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (T : V →L[ℝ] W) (G : Field M V 2) (x : M) :
    traceForm hg (mapValues T G) x = T (traceForm hg G x) := by
  obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) x
  rw [traceForm, traceForm, Sequence.Bundle.trace_apply hg e.property,
    Sequence.Bundle.trace_apply hg e.property, map_sum]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The square of the `L²` norm as an integral. -/
theorem size_sq {U : Field M V i} (h : MemLp (length hg U) 2 (volumeMeasure hg)) :
    size hg 2 U ^ 2 = ∫ x, length hg U x ^ 2 ∂volumeMeasure hg := by
  rw [size, ← Lp.norm_toLp _ h, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx]
  exact (sq (length hg U x)).symm

/-- Parseval's identity in `L²`. -/
theorem size_components {U : Field M V i} (h : MemLp (length hg U) 2 (volumeMeasure hg))
    (hk : ∀ k, MemLp (length hg (mapValues (innerSL ℝ (b k)) U)) 2 (volumeMeasure hg)) :
    ∑ k, size hg 2 (mapValues (innerSL ℝ (b k)) U) ^ 2 = size hg 2 U ^ 2 := by
  simp only [size_sq hg h, size_sq hg (hk _)]
  rw [← integral_finsetSum _ fun k _ => (hk k).integrable_sq]
  exact integral_congr_ae (.of_forall fun x => length_components hg b U x)

/-- Parseval's identity for a function in `L²`. -/
theorem norm_components {f : M → V} (h : MemLp f 2 (volumeMeasure hg)) :
    ∑ k, (eLpNorm (fun x => ⟪b k, f x⟫) 2 (volumeMeasure hg)).toReal ^ 2 =
      (eLpNorm f 2 (volumeMeasure hg)).toReal ^ 2 := by
  have hk (k : ι) : MemLp (fun x => ⟪b k, f x⟫) 2 (volumeMeasure hg) := h.const_inner (b k)
  rw [norm_sq_integral h]
  simp only [norm_sq_integral (hk _)]
  rw [← integral_finsetSum _ fun k _ => (hk k).norm.integrable_sq]
  exact integral_congr_ae (.of_forall fun x => b.sum_sq_norm_inner_right (f x))

end Parseval

section Bochner

variable {M V : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {g : BilinearField I M} {hg : IsRiemannian I g} {C K : ℝ}

/-- The Hessian bound of Lemma `st:coulomb-restart:bochner-lemma` for vector values. -/
theorem bochner_vector (hS : IsSobolev hg C) (hK : 0 ≤ K) (hR : IsRicci hg K)
    {v : M → V} {w : Field M V 1} {h : Field M V 2} (hv : IsX hg v w h) :
    MemLp (traceForm hg h) 2 (volumeMeasure hg) ∧
    size hg 2 h ≤ √2 * (eLpNorm (traceForm hg h) 2 (volumeMeasure hg)).toReal +
      3 * √3 / 4 * C ^ 3 * K ^ 2 * size hg 2 w := by
  letI := FiniteDimensional.complete ℝ V
  let b := stdOrthonormalBasis ℝ V
  have hk (k) := bochner_bound hS hK hR (hv.mapValues (innerSL ℝ (b k)))
  have ht := hv.hessian.trace
  refine ⟨ht, ?_⟩
  let c : ℝ := 3 * √3 / 4 * C ^ 3 * K ^ 2
  have hc : 0 ≤ c := by have := hS.1; positivity
  let A : EuclideanSpace ℝ (Fin (finrank ℝ V)) := WithLp.toLp 2 fun k =>
    size hg 2 (mapValues (innerSL ℝ (b k)) h)
  let T : EuclideanSpace ℝ (Fin (finrank ℝ V)) := WithLp.toLp 2 fun k =>
    (eLpNorm (fun x => ⟪b k, traceForm hg h x⟫) 2 (volumeMeasure hg)).toReal
  let D : EuclideanSpace ℝ (Fin (finrank ℝ V)) := WithLp.toLp 2 fun k =>
    size hg 2 (mapValues (innerSL ℝ (b k)) w)
  have hs {x : EuclideanSpace ℝ (Fin (finrank ℝ V))} {r : ℝ} (hr : 0 ≤ r)
      (he : ∑ k, x k ^ 2 = r ^ 2) : ‖x‖ = r := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [he, Real.sqrt_sq hr]
  have hA : ‖A‖ = size hg 2 h := hs ENNReal.toReal_nonneg
    (size_components hg b hv.hessian.memLp fun k => (hv.mapValues (innerSL ℝ (b k))).hessian.memLp)
  have hT : ‖T‖ = (eLpNorm (traceForm hg h) 2 (volumeMeasure hg)).toReal :=
    hs ENNReal.toReal_nonneg (norm_components hg b ht)
  have hD : ‖D‖ = size hg 2 w := hs ENNReal.toReal_nonneg
    (size_components hg b hv.differential.memLp fun k =>
      (hv.mapValues (innerSL ℝ (b k))).differential.memLp)
  have hle : ‖A‖ ≤ ‖√2 • T + c • D‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    have h₁ := (hk k).2.2
    rw [show traceForm hg (mapValues (innerSL ℝ (b k)) h) = fun x => ⟪b k, traceForm hg h x⟫ from
      funext fun x => traceForm_mapValues hg _ h x] at h₁
    refine (Real.norm_of_nonneg (show 0 ≤ A k from ENNReal.toReal_nonneg)).trans_le ?_
    exact h₁.trans (le_abs_self _)
  rw [← hA, ← hT, ← hD]
  refine hle.trans ((norm_add_le _ _).trans (le_of_eq ?_))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_of_nonneg hc]

end Bochner

end Curvature.Coulomb
