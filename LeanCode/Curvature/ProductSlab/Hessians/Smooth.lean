import Curvature.ProductSlab.Hessians.Result

/-!
# Smooth arrays with a product source

Lemma `st:fd154-3:smooth-hessians` for arrays. The lengths of an array, of its entrywise
differentials and of the ordered frame derivatives `(e_i e_j U)` are square sums over all entries.
The constant is fixed after `R` and `K_ℓ`, before the admissible family, the tolerances, the leaf
and the arrays.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.ProductSlab.ProductSource

open DivCurl (arrayNorm arrayNorm_nonneg)
open Harmonic (X laplacian volumeMeasure)
open LeafHessian (HessianData Tolerances along length_along length_differential second
  second_continuous second_eq)
open LeafInverse (Frame)
open ReferenceLapse (Length)
open Strategy (entry_le_norm norm_le_sum)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

section Lengths

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {ι : Type*} [Fintype ι]

/-- The length `|U|` of an array of scalars. -/
def size (U : ι → M → ℝ) (x : M) : ℝ := arrayNorm fun i => U i x

/-- The length `|dU|` of the differentials of all entries. -/
def slope (hg : IsRiemannian I g) (U : ι → M → ℝ) (x : M) : ℝ :=
  arrayNorm fun i => hg.differentialNorm (U i) x

/-- The length of the array `(e_i e_j U)_{ij}` over all entries and all ordered pairs. -/
def hessians (F : Frame g) (U : ι → M → ℝ) (x : M) : ℝ :=
  arrayNorm fun p : ι × Fin 3 × Fin 3 => along F p.2.1 (along F p.2.2 (U p.1)) x

/-- A square sum over pairs is the square sum of the partial lengths. -/
theorem arrayNorm_prod {J : Type*} [Fintype J] (P : ι × J → ℝ) :
    arrayNorm P = arrayNorm fun i => arrayNorm fun j => P (i,j) := by
  rw [arrayNorm,arrayNorm,Fintype.sum_prod_type]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => (DivCurl.arrayNorm_sq _).symm)

omit [IsManifold I ∞ M] in
theorem hessians_eq (F : Frame g) (U : ι → M → ℝ) (x : M) :
    hessians F U x = arrayNorm fun i => second F (U i) x := by
  refine (arrayNorm_prod _).trans (congrArg arrayNorm (funext fun i => ?_))
  rw [second_eq,arrayNorm,Fintype.sum_prod_type]

/-- In an orthonormal frame `|dU|` is the square sum of the frame derivatives of all entries. -/
theorem slope_eq (hg : IsRiemannian I g) (F : Frame g) (U : ι → M → ℝ) (x : M) :
    slope hg U x = arrayNorm fun p : ι × Fin 3 => along F p.2 (U p.1) x := by
  refine Eq.trans (congrArg arrayNorm (funext fun i => ?_)) (arrayNorm_prod _).symm
  exact (congrFun (length_differential hg (U i)) x).symm.trans (length_along F hg (U i) x)

end Lengths

/-- **Lemma** `st:fd154-3:smooth-hessians`. On `ℝ³` with the identity chart take `z` to be the
identity. The number of entries of `U` enters as a factor, the one of `V` does not enter. -/
theorem smooth_hessians {R K : ℝ} (_ : 1 ≤ R) (hK : 1 ≤ K) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (N : ℝ → ℝ) (γ β : ℝ), Tolerances N γ β →
    ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M] [MeasurableSpace M]
      [BorelSpace M] [SecondCountableTopology M] (g : BilinearField I M) (hg : IsRiemannian I g)
      (z : Diffeomorph I I M X ∞) (F : Frame g), HessianData z F hg R K γ β →
    ∀ (ι κ : Type*) [Fintype ι] [Fintype κ] (U : ι → M → ℝ) (V : κ → M → ℝ) (Y : M → ℝ),
      (∀ i, ContMDiff I ℝ₀ ∞ (U i)) → (∀ k, ContMDiff I ℝ₀ ∞ (V k)) → (∀ x, 0 ≤ Y x) →
      MemLp (size U) 6 (volumeMeasure hg) → MemLp (slope hg U) 2 (volumeMeasure hg) →
      MemLp Y 2 (volumeMeasure hg) →
      eLpNorm (size V) 2 (volumeMeasure hg) + eLpNorm (slope hg V) 2 (volumeMeasure hg) < ⊤ →
      (∀ x, size (fun i => laplacian hg (U i)) x ≤ size V x * Y x) →
      eLpNorm (size U) 4 (volumeMeasure hg) + eLpNorm (size U) 6 (volumeMeasure hg) +
          (⨆ x, ENNReal.ofReal (size U x)) + eLpNorm (slope hg U) 2 (volumeMeasure hg) +
          eLpNorm (slope hg U) 3 (volumeMeasure hg) +
          eLpNorm (hessians F U) (3/2) (volumeMeasure hg) ≤
        ENNReal.ofReal (C * Fintype.card ι) * ((eLpNorm (size V) 2 (volumeMeasure hg) +
          eLpNorm (slope hg V) 2 (volumeMeasure hg)) * eLpNorm Y 2 (volumeMeasure hg)) := by
  obtain ⟨C,hC,h⟩ := entry_bounds hK
  refine ⟨C,hC,?_⟩
  intro N γ β hT M _ _ _ _ _ _ g hg z F hd ι κ _ _ U V Y hU hV hY u₆ u₂ mY hP hf
  have H := Length.array hg hV
  have hs (i : ι) : Continuous (hg.differentialNorm (U i)) :=
    hg.continuous_differentialNorm ((hU i).of_le (by simp))
  have e (i : ι) := h R N γ β hT M g hg z F hd (U i) _ _ Y (hU i) H hY
    ⟨(hU i).continuous.aestronglyMeasurable,(eLpNorm_mono fun x => by
      rw [Real.norm_eq_abs,Real.norm_of_nonneg (show 0 ≤ size U x from arrayNorm_nonneg _)]
      exact entry_le_norm (fun i => U i x) i).trans_lt u₆.2⟩
    ⟨(hs i).aestronglyMeasurable,(eLpNorm_mono fun x => by
      rw [Real.norm_eq_abs,Real.norm_of_nonneg (show 0 ≤ slope hg U x from arrayNorm_nonneg _)]
      exact entry_le_norm (fun i => hg.differentialNorm (U i) x) i).trans_lt u₂.2⟩
    ⟨H.continuous_left.aestronglyMeasurable,le_self_add.trans_lt hP⟩
    ⟨H.continuous.aestronglyMeasurable,le_add_self.trans_lt hP⟩ mY
    fun x => (entry_le_norm (fun i => laplacian hg (U i) x) i).trans (hf x)
  have hu (p : ℝ≥0∞) (hp : 1 ≤ p) :=
    array_norm_le (hg := hg) (fun i => (hU i).continuous) hp
  have hd (p : ℝ≥0∞) (hp : 1 ≤ p) := array_norm_le (hg := hg) hs hp
  have hh : eLpNorm (hessians F U) (3/2) (volumeMeasure hg) ≤
      ∑ i, eLpNorm (second F (U i)) (3/2) (volumeMeasure hg) := by
    rw [show hessians F U = fun x => arrayNorm fun i => second F (U i) x from
      funext (hessians_eq F U)]
    refine array_norm_le (fun i => second_continuous F hg (hU i)) ?_
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    norm_num
  have hsup : (⨆ x, ENNReal.ofReal (size U x)) ≤ ∑ i, ⨆ x, ENNReal.ofReal |U i x| :=
    iSup_le fun x => by
      refine (ENNReal.ofReal_le_ofReal (norm_le_sum fun i => U i x)).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _]
      exact Finset.sum_le_sum fun i _ => le_iSup (fun x => ENNReal.ofReal |U i x|) x
  refine le_trans ?_ ((Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => e i).trans_eq ?_)
  · simp only [Finset.sum_add_distrib]
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (hu 4 (by norm_num))
      (hu 6 (by norm_num))) hsup) (hd 2 one_le_two)) (hd 3 (by norm_num))) hh
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,mul_comm C,
      ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    rfl

end Curvature.ProductSlab.ProductSource
