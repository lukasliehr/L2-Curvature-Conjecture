import Curvature.Recovery.CapWords.Curvature

/-!
# The intrinsic sizes in terms of ordered products

For Proposition `st:a25-cap-data:restart`. On a cap the frame components of `∇^i Ric` and
`∇^{i+1} k` are combinations of the products of weight `i+2` of the entries of `d^p A` (weight
`p+1`) and `d^p 𝐑` (weight `p+2`), with a budget depending only on `i`. Hence the term of order `i`
in the intrinsic size is bounded by a common `L²` bound of these products.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery.CapWords

open CapProducts
open Connection (Setting)
open Conversion (component)
open Harmonic (X volumeMeasure)

/-- A budget for the components of `∇^i Ric` and `∇^{i+1} k`. -/
def expansionBudget (i : ℕ) : ℝ :=
  (1 + correctionBudget 2 i) * (4 * 2 ^ i) + (1 + correctionBudget 2 (i + 1))

theorem expansionBudget_nonneg (i : ℕ) : 0 ≤ expansionBudget i := by
  have h₁ := correctionBudget_nonneg 2 i
  have h₂ := correctionBudget_nonneg 2 (i + 1)
  rw [expansionBudget]
  positivity

/-- The constant that sums the components of the two tensors of order `i`. -/
def termConstant (i : ℕ) : ℝ :=
  (Fintype.card (Fin (2 + i) → Fin 3) + Fintype.card (Fin (2 + (i + 1)) → Fin 3)) *
    expansionBudget i

theorem termConstant_nonneg (i : ℕ) : 0 ≤ termConstant i :=
  mul_nonneg (by positivity) (expansionBudget_nonneg i)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} (P : FramedProduct C 0 S Λ)

/-- The products of weight `i+2` with at least one factor and at most one curvature factor. -/
abbrev capTerms (s : P.J) (i : ℕ) : Set (X → ℝ) := leafLong C 𝓘(ℝ,X) (P.leaf s) 1 1 (i + 2)

variable {P} {s : P.J}

theorem capTerms_smooth (i : ℕ) : ∀ F ∈ capTerms P s i, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ F := fun F hF =>
  Coarea.scalar_contMDiff (long_smooth (C.smooth_leafE (P.slab.level s))
    (leaf_array_smooth (P.slab.level s) (spaceArray_smooth C))
    (leaf_array_smooth (P.slab.level s) (curvature_smooth C)) F hF)

/-- The components of `∇^i Ric`. -/
theorem ricci_expansion (i : ℕ) (V : Fin (2 + i) → Fin 3) :
    Combo (capTerms P s i) (expansionBudget i) (component C (P.slab.level s)
      ((C.spatial (P.slab.level s)).ricciJetTensor i) V) := by
  have h : Combo (leafLong C 𝓘(ℝ,X) (P.leaf s) 1 1 (2 + i))
      ((1 + correctionBudget 2 i) * (4 * (2:ℕ) ^ i)) (component C (P.slab.level s)
        (Cap.jets (P.slab.level s).atlas (C.spatial (P.slab.level s)).toSmoothMetric
          ((C.spatial (P.slab.level s)).regular_ricciJetTensor (P.slab.level s).atlas
            Initial.basis 0) i).val V) :=
    jets_combo C (P.slab.level s) ((C.spatial (P.slab.level s)).regular_ricciJetTensor
      (P.slab.level s).atlas Initial.basis 0) (ricci_leaf C (P.slab.level s) P.slab.vacuum)
        (by norm_num) i V
  rw [Conversion.jets_ricci C (P.slab.level s) i] at h
  refine h.mono (congrArg (leafLong C 𝓘(ℝ,X) (P.leaf s) 1 1) (Nat.add_comm 2 i)).le ?_
  have h₂ := correctionBudget_nonneg 2 (i + 1)
  rw [expansionBudget,Nat.cast_ofNat]
  linarith

/-- The components of `∇^{i+1} k`. -/
theorem second_expansion (i : ℕ) (V : Fin (2 + (i + 1)) → Fin 3) :
    Combo (capTerms P s i) (expansionBudget i) (component C (P.slab.level s)
      ((C.spatial (P.slab.level s)).covJets (P.slab.leafForm_regular s) (i + 1)) V) := by
  have h : Combo (leafLong C 𝓘(ℝ,X) (P.leaf s) 1 0 (1 + (i + 1)))
      ((1 + correctionBudget 2 (i + 1)) * (1 * (1:ℕ) ^ (i + 1))) (component C (P.slab.level s)
        ((C.spatial (P.slab.level s)).covJets (P.slab.leafForm_regular s) (i + 1)) V) :=
    jets_combo C (P.slab.level s) (C.regular_leafK (P.slab.level s) Initial.basis)
      (second_component_leaf C (P.slab.level s)) le_rfl (i + 1) V
  refine h.mono ((long_mono le_rfl zero_le_one).trans
    (congrArg (leafLong C 𝓘(ℝ,X) (P.leaf s) 1 1) (by omega)).le) ?_
  have h₁ := correctionBudget_nonneg 2 i
  have h₃ : 0 ≤ (1 + correctionBudget 2 i) * (4 * 2 ^ i) := by positivity
  rw [expansionBudget,Nat.cast_one,one_pow,mul_one,mul_one]
  linarith

/-- A common `L²` bound of the products bounds the intrinsic norm of a tensor. -/
theorem tensorL2_le {q i : ℕ} (T : Cap.Ambient 𝓘(ℝ,X) X 0 q) {k : ℝ}
    (hT : ∀ V, Combo (capTerms P s i) k (component C (P.slab.level s) T V)) {R : ℝ≥0∞}
    (hR : ∀ F ∈ capTerms P s i, eLpNorm F 2 (P.slab.leaves.measure s) ≤ R) :
    (C.spatial (P.slab.level s)).tensorL2 T ≤
      ENNReal.ofReal (Fintype.card (Fin q → Fin 3) * k) * R := by
  have h := (Represented.of_entries (G := fun x V => component C (P.slab.level s) T V x) hT).norm_le
    (μ := P.slab.leaves.measure s) (p := 2) (by norm_num) id
      (fun F hF => (capTerms_smooth i F hF).continuous.aestronglyMeasurable) hR
  refine Eq.trans_le ?_ h
  exact congrArg (fun f => eLpNorm f 2 (P.slab.leaves.measure s))
    (funext fun x => length_components C (P.slab.level s) T x)

/-- The term of order `i` in the intrinsic size. -/
theorem intrinsicTerm_le {i : ℕ} {R : ℝ≥0∞}
    (hR : ∀ F ∈ capTerms P s i, eLpNorm F 2 (P.slab.leaves.measure s) ≤ R) :
    (C.spatial (P.slab.level s)).intrinsicTerm (P.slab.leafForm_regular s) i ≤
      ENNReal.ofReal (termConstant i) * R := by
  have hb := expansionBudget_nonneg i
  refine (add_le_add (tensorL2_le _ (ricci_expansion i) hR)
    (tensorL2_le _ (second_expansion i) hR)).trans_eq ?_
  rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity),termConstant,add_mul]

end Curvature.Recovery.CapWords
