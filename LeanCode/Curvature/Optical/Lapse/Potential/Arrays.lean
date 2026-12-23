import Curvature.ProductSlab.Potential.Coefficients
import Curvature.Recovery.Entry.Basic
import Curvature.Strategy.Framed.Estimates.SpatialHessian
import Curvature.Strategy.Schematic

/-!
# Arrays of the normalized potential

For `st:fd154-4:spatial` and the theorems `st:a20-reference-potential`. The potential `B` is
measured by its eighteen independent lowered entries, as the spatial connection. The covariant
Hessians of all entries are square sums over the frame components, and the alternating curl costs
the factor `√2`, since each ordered pair of spatial slots occurs in one output only.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_sq)
open Framed (len len_continuous len_nonneg)
open Harmonic (X laplacian volumeMeasure)
open Strategy (Pair norm_le_sum)
open WeylArray (epsilon)

section Lengths

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem arrayNorm_mono {P Q : ι → ℝ} (h : ∀ i, |P i| ≤ |Q i|) : arrayNorm P ≤ arrayNorm Q :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => sq_le_sq.mpr (h i))

/-- The square sum of a double array is the square sum of the partial lengths. -/
theorem len_partial (V : ι × κ → ChartPoint → ℝ) (z : ChartPoint) :
    len V z = arrayNorm fun j => len (fun i => V (i,j)) z := by
  rw [len, arrayNorm, arrayNorm, Fintype.sum_prod_type_right]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun j _ => (arrayNorm_sq _).symm)

theorem len_partial_le (V : ι × κ → ChartPoint → ℝ) (z : ChartPoint) :
    len V z ≤ ∑ j, len (fun i => V (i,j)) z := by
  rw [len_partial]
  exact (norm_le_sum _).trans_eq (Finset.sum_congr rfl fun j _ => abs_of_nonneg (len_nonneg _ _))

theorem partial_le (V : ι × κ → ChartPoint → ℝ) (z : ChartPoint) (j : κ) :
    len (fun i => V (i,j)) z ≤ len V z := by
  rw [len_partial V]
  exact (le_abs_self _).trans (Strategy.entry_le_norm (fun j => len (fun i => V (i,j)) z) j)

/-- The alternating sum of products is bounded with the factor two. -/
theorem curl_square (W : Fin 3 → Fin 3 → ℝ) :
    ∑ i, (∑ j, ∑ l, epsilon i j l * W j l) ^ 2 ≤ 2 * ∑ j, ∑ l, W j l ^ 2 := by
  have h₀ : ∑ j, ∑ l, epsilon 0 j l * W j l = W 1 2 - W 2 1 := by
    simp +decide [Fin.sum_univ_three, epsilon, barL, barR]
    ring
  have h₁ : ∑ j, ∑ l, epsilon 1 j l * W j l = W 2 0 - W 0 2 := by
    simp +decide [Fin.sum_univ_three, epsilon, barL, barR]
    ring
  have h₂ : ∑ j, ∑ l, epsilon 2 j l * W j l = W 0 1 - W 1 0 := by
    simp +decide [Fin.sum_univ_three, epsilon, barL, barR]
    ring
  rw [Fin.sum_univ_three, h₀, h₁, h₂]
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (W 1 2 + W 2 1), sq_nonneg (W 2 0 + W 0 2), sq_nonneg (W 0 1 + W 1 0),
    sq_nonneg (W 0 0), sq_nonneg (W 1 1), sq_nonneg (W 2 2)]

/-- The alternating curl of an array of slopes `W (j,(l,p)) = e_j U_(l,p)`. -/
def curlArray (W : Fin 3 × Fin 3 × κ → ChartPoint → ℝ) (a : Fin 3 × κ) (z : ChartPoint) : ℝ :=
  ∑ j, ∑ l, epsilon a.1 j l * W (j,l,a.2) z

theorem curlArray_len (W : Fin 3 × Fin 3 × κ → ChartPoint → ℝ) (z : ChartPoint) :
    len (curlArray W) z ≤ √2 * len W z := by
  rw [len, len, arrayNorm, arrayNorm, ← Real.sqrt_mul zero_le_two]
  refine Real.sqrt_le_sqrt ?_
  rw [Fintype.sum_prod_type_right]
  refine (Finset.sum_le_sum fun p _ => curl_square fun j l => W (j,l,p) z).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm, Fintype.sum_prod_type]
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [Finset.sum_comm, Fintype.sum_prod_type]

omit [Fintype κ] in
theorem curlArray_smooth {s : ℝ} {W : Fin 3 × Fin 3 × κ → ChartPoint → ℝ}
    (hW : ∀ p, ContDiffOn ℝ ∞ (W p) (slab s)) (a : Fin 3 × κ) :
    ContDiffOn ℝ ∞ (curlArray W a) (slab s) :=
  ContDiffOn.sum fun _ _ => ContDiffOn.sum fun _ _ => contDiffOn_const.mul (hW _)

end Lengths

namespace Framed

variable {s : ℝ} (B : Framed s) {t : ℝ} {z : ChartPoint} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : ChartPoint → ℝ} {p : ℝ≥0∞}

/-- The components `∇²U(e_i,e_j)` of the leaf Hessians of all entries. -/
def hessians (U : ι → ChartPoint → ℝ) (a : (Fin 3 × Fin 3) × ι) : ChartPoint → ℝ :=
  B.hessArray (U a.2) a.1

/-- The square sum of the components is the one of the tensor lengths of the covariant Hessians. -/
theorem hessians_len {U : ι → ChartPoint → ℝ} (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab s))
    (ht : t ∈ Icc 0 s) (x : X) : len (B.hessians U) (t,x) =
      arrayNorm fun i => Green.LogLapse.P (B.leaf_riemannian ht) (fun y => U i (t,y)) x := by
  rw [len_partial]
  exact congrArg arrayNorm (funext fun i => (B.hessian_len (hU i) ht x).symm)

omit [Fintype ι] in
theorem hessians_smooth {U : ι → ChartPoint → ℝ} (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab s))
    (a : (Fin 3 × Fin 3) × ι) : ContDiffOn ℝ ∞ (B.hessians U a) (slab s) :=
  B.hessArray_smooth (hU a.2) a.1

theorem lap_leaf (hf : ContDiffOn ℝ ∞ f (slab s)) (ht : t ∈ Icc 0 s) (x : X) :
    laplacian (B.leaf_riemannian ht) (fun y => f (t,y)) x = B.lap f (t,x) := B.laplacian_ds ht hf x

/-- The operator `H = Δ_g f + ∑ a_j e_j f` of `Framed.spatialWave` with `a = d log n`. -/
theorem spatialWave_leaf (hf : ContDiffOn ℝ ∞ f (slab s)) (ht : t ∈ Icc 0 s) (x : X) :
    B.spatialWave f (t,x) = laplacian (B.leaf_riemannian ht) (fun y => f (t,y)) x +
      ∑ j, B.ds (fun y => Real.log (B.n y)) j (t,x) * B.ds f j (t,x) := by
  rw [B.lap_leaf hf ht]
  rfl

/-- The norm of a double array is at most the sum of the norms of its parts. -/
theorem leafNorm_partial_le {V : ι × κ → ChartPoint → ℝ}
    (hV : ∀ a, ContDiffOn ℝ ∞ (V a) (slab s)) (ht : t ∈ Icc 0 s) (hp : 1 ≤ p) :
    B.leafNorm t p V ≤ ∑ j, B.leafNorm t p fun i => V (i,j) := by
  simp only [B.leafNorm_eq ht]
  refine (eLpNorm_mono (g := ∑ j, fun x : X => len (fun i => V (i,j)) (t,x)) fun x => ?_).trans
    (eLpNorm_sum_le (fun j _ => (len_continuous (fun i => hV (i,j)) ht).aestronglyMeasurable) hp)
  rw [Finset.sum_apply, Real.norm_of_nonneg (len_nonneg _ _), Real.norm_eq_abs]
  exact (len_partial_le V (t,x)).trans (le_abs_self _)

theorem leafNorm_mono_len {U : ι → ChartPoint → ℝ} {V : κ → ChartPoint → ℝ} (ht : t ∈ Icc 0 s)
    {c : ℝ} (h : ∀ z ∈ slab s, len U z ≤ c * len V z) :
    B.leafNorm t p U ≤ ENNReal.ofReal c * B.leafNorm t p V := by
  rw [B.leafNorm_eq ht, B.leafNorm_eq ht]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) p
  rw [Real.norm_of_nonneg (len_nonneg _ _), Real.norm_of_nonneg (len_nonneg _ _)]
  exact h _ ⟨ht, mem_univ x⟩

end Framed

namespace PotentialData

variable {P : PotentialParameters} {S m : ℝ} (D : PotentialData P S m) {t : ℝ} {z : ChartPoint}

/-- The eighteen independent lowered entries of the potential `B`. -/
def potentials (a : Fin 3 × Pair) (z : ChartPoint) : ℝ := D.B a.1 z a.2.val.1 a.2.val.2

theorem potentials_smooth (a : Fin 3 × Pair) : ContDiffOn ℝ ∞ (D.potentials a) (slab S) :=
  D.smooth_B a.1 a.2.val.1 a.2.val.2

/-- The independent entries of `curl A`. -/
theorem curlArray_pairs (a : Fin 3 × Pair) (z : ChartPoint) :
    curlArray (D.d D.pairs) a z = D.loweredCurl a.1 z a.2.val.1 a.2.val.2 := rfl

theorem curl_continuous (ht : t ∈ Icc 0 S) (i : Fin 3) (α β : Fin 4) :
    Continuous fun x : X => D.loweredCurl i (t,x) α β := by
  change Continuous fun x : X => ∑ j, ∑ l : Fin 3, epsilon i j l * D.ds (D.conn l.succ α β) j (t,x)
  exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun l _ => continuous_const.mul
    (Framed.slice_smooth (D.ds_smooth (D.conn_smooth l.succ α β) j) ht).continuous

end PotentialData
end Curvature.Optical.Lapse
