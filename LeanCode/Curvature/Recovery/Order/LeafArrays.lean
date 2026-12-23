import Curvature.Connection.Equations.Evaluate
import Curvature.Recovery.Order.SpatialData

/-!
# The scalar inputs for arrays on a level

The estimates (S), (E2), (E3) and the gradient estimate of `st:fd175-1:spatial-data` are stated for
smooth real functions on a leaf. Applied to every entry of a smooth array on the slab they give the
same estimates for the array, with the number of entries as a factor. The square of the length of
a word array is the sum over the entries, which compares the array with its entries in both
directions.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Level Setting ev ev_apply)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_sq)
open Green (covectorLength)
open Harmonic (X laplacian volumeMeasure)
open LeafHessian (second)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {κ : Type*} {U : M → κ → ℝ}

/-- The entrywise leaf Laplacian of an array. -/
def lapField (U : M → κ → ℝ) (p : M) (b : κ) : ℝ := C.lap (fun q => U q b) p

/-- The leaf Laplacian of a smooth function on the slab is smooth. -/
theorem lap_smooth {f : M → ℝ} (hf : SmoothScalar I f) : SmoothScalar I (C.lap f) := by
  have h : (C.algebra.lap ⟨f,hf⟩).1 = C.lap f := funext fun p => C.ev_lap p ⟨f,hf⟩
  exact h ▸ (C.algebra.lap ⟨f,hf⟩).2

variable {C} in
theorem SmoothArray.lapField (h : SmoothArray I U) : SmoothArray I (lapField C U) :=
  fun b => lap_smooth C (h b)

/-! ### Entries -/

section Entries

variable [Fintype κ] {β : Type*} [Fintype β] (W : β → List (Fin 4))

/-- One entry of an array. -/
def entryField (U : M → κ → ℝ) (b : κ) : M → Unit → ℝ := single fun p => U p b

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [Fintype κ] in
theorem entryField_smooth (hU : SmoothArray I U) (b : κ) : SmoothArray I (entryField U b) :=
  fun _ => hU b

theorem words_entries (U : M → κ → ℝ) (p : M) :
    arrayNorm (words C W U p) ^ 2 = ∑ b, arrayNorm (words C W (entryField U b) p) ^ 2 := by
  simp only [arrayNorm_sq]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ =>
    (Fintype.sum_unique fun y : Unit => words C W (entryField U b) p (a,y) ^ 2).symm

theorem words_entry_le (U : M → κ → ℝ) (p : M) (b : κ) :
    arrayNorm (words C W (entryField U b) p) ≤ arrayNorm (words C W U p) := by
  refine le_of_sq_le_sq ?_ (arrayNorm_nonneg _)
  rw [words_entries C W U]
  exact Finset.single_le_sum (f := fun b => arrayNorm (words C W (entryField U b) p) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ b)

theorem words_le_entries (U : M → κ → ℝ) (p : M) :
    arrayNorm (words C W U p) ≤ ∑ b, arrayNorm (words C W (entryField U b) p) := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ => arrayNorm_nonneg _)
  rw [words_entries C W U]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => arrayNorm_nonneg _

end Entries

/-! ### Norms on a level -/

section Level

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {s : ℝ} {j : N → M}
  (L : Level I 𝓘(ℝ,X) t s j) [Fintype κ] {K : ℝ} {p q r : ℝ≥0∞}

/-- The norm of an array on a level of the clock. -/
def levelSize (p : ℝ≥0∞) (U : M → κ → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => arrayNorm (U (j x))) p (volumeMeasure (C.spatial L))

omit [FiniteDimensional ℝ E] [SecondCountableTopology N] [ChartedSpace X N]
  [IsManifold 𝓘(ℝ,X) ∞ N] in
theorem level_measurable (hj : Continuous j) (hU : SmoothArray I U) :
    Measurable fun x => arrayNorm (U (j x)) :=
  measurable_length (hU.continuous.comp hj).measurable

theorem level_entry_le (U : M → κ → ℝ) {β : Type*} [Fintype β] (W : β → List (Fin 4)) (b : κ) :
    levelSize C L p (words C W (entryField U b)) ≤ levelSize C L p (words C W U) :=
  eLpNorm_mono_real fun x => by
    rw [Real.norm_of_nonneg (arrayNorm_nonneg _)]
    exact words_entry_le C W U (j x) b

theorem level_le_entries (hp : 1 ≤ p) (hU : SmoothArray I U) {β : Type*} [Fintype β]
    (W : β → List (Fin 4)) : levelSize C L p (words C W U) ≤
      ∑ b, levelSize C L p (words C W (entryField U b)) := by
  refine extended_sum (f := fun x => arrayNorm (words C W U (j x)))
    (a := fun b x => arrayNorm (words C W (entryField U b) (j x))) hp (fun b => ?_)
    (Eventually.of_forall fun x => ?_)
  · exact (level_measurable L.smooth.continuous
      ((entryField_smooth hU b).words W)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (arrayNorm_nonneg _)]
    exact words_le_entries C W U (j x)

/-- The norm of a function on the slab and of the array with this entry. -/
theorem level_single (f : M → ℝ) :
    levelSize C L p (single f) = eLpNorm (fun x => f (j x)) p (volumeMeasure (C.spatial L)) := by
  refine (congrArg (fun u => eLpNorm u p (volumeMeasure (C.spatial L)))
    (funext fun x => single_length f (j x))).trans ?_
  exact eLpNorm_norm fun x => f (j x)

omit [Fintype κ] in
/-- The slope of an entry is the norm of its gradient array. -/
theorem slope_entry (hU : SmoothArray I U) (b : κ) :
    slope (C.spatial L) p (fun x => U (j x) b) = levelSize C L p (grad C (entryField U b)) :=
  congrArg (fun u => eLpNorm u p (volumeMeasure (C.spatial L)))
    (funext fun x => length_restrict C L (hU b) x)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [Fintype κ] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N] [IsManifold 𝓘(ℝ,X) ∞ N] in
include L in
theorem leaf_entry_smooth (hU : SmoothArray I U) (b : κ) :
    ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ fun x => U (j x) b :=
  (Coarea.scalar_contMDiff (hU b)).comp L.smooth

theorem entry_norm_le (U : M → κ → ℝ) (b : κ) :
    eLpNorm (fun x => U (j x) b) p (volumeMeasure (C.spatial L)) ≤ levelSize C L p U :=
  eLpNorm_mono_real fun x => by
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (arrayNorm_nonneg _)
    rw [arrayNorm_sq]
    exact Finset.single_le_sum (f := fun b => U (j x) b ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ b)

theorem memLp_entry (hU : SmoothArray I U) (b : κ) (h : levelSize C L p U < ⊤) :
    MemLp (fun x => U (j x) b) p (volumeMeasure (C.spatial L)) :=
  ⟨(leaf_entry_smooth L hU b).continuous.aestronglyMeasurable,
    (entry_norm_le C L U b).trans_lt h⟩

theorem memLp_slope (hU : SmoothArray I U) (b : κ) (h : levelSize C L p (grad C U) < ⊤) :
    MemLp (covectorLength (inducedField 𝓘(ℝ,X) I j g) (mvfderiv 𝓘(ℝ,X) fun x => U (j x) b)) p
      (volumeMeasure (C.spatial L)) := by
  have he : covectorLength (inducedField 𝓘(ℝ,X) I j g) (mvfderiv 𝓘(ℝ,X) fun x => U (j x) b) =
      fun x => arrayNorm (grad C (entryField U b) (j x)) :=
    funext fun x => length_restrict C L (hU b) x
  rw [he]
  exact ⟨(level_measurable L.smooth.continuous (entryField_smooth hU b).grad).aestronglyMeasurable,
    (level_entry_le C L U _ b).trans_lt h⟩

theorem level_le_norms (hp : 1 ≤ p) (hU : SmoothArray I U) : levelSize C L p U ≤
    ∑ b, eLpNorm (fun x => U (j x) b) p (volumeMeasure (C.spatial L)) := by
  refine (extended_sum (f := fun x => arrayNorm (U (j x))) (a := fun b x => |U (j x) b|) hp
    (fun b => (leaf_entry_smooth L hU b).continuous.abs.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)).trans_eq
      (Finset.sum_congr rfl fun b _ => eLpNorm_norm fun x => U (j x) b)
  rw [Real.norm_of_nonneg (arrayNorm_nonneg _)]
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [arrayNorm_sq]
  refine (Finset.sum_le_sum fun b _ => (sq_abs _).ge).trans
    (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _)

/-! ### Estimates -/

theorem sum_entries_le {a : κ → ℝ≥0∞} {A : ℝ≥0∞} (h : ∀ b, a b ≤ A) :
    ∑ b, a b ≤ (Fintype.card κ : ℝ≥0∞) * A :=
  (Finset.sum_le_sum fun b _ => h b).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ])

variable (hU : SmoothArray I U)
include hU

/-- The Sobolev inequality in (S) for a smooth array. -/
theorem level_sobolev (hS : SobolevInput (C.spatial L) K)
    (hpq : p = 2 ∧ q = 6 ∨ p = 3/2 ∧ q = 3)
    (hr : ∃ r : ℝ≥0∞, 1 ≤ r ∧ r < ⊤ ∧ levelSize C L r U < ⊤)
    (hp : levelSize C L p (grad C U) < ⊤) : levelSize C L q U ≤
      (Fintype.card κ : ℝ≥0∞) * (ENNReal.ofReal K * levelSize C L p (grad C U)) := by
  obtain ⟨r,hr₁,hr₂,hr₃⟩ := hr
  have hq : 1 ≤ q := by rcases hpq with ⟨-,rfl⟩ | ⟨-,rfl⟩ <;> norm_num
  refine (level_le_norms C L hq hU).trans (sum_entries_le fun b => ?_)
  refine (hS.embedding p q hpq _ (leaf_entry_smooth L hU b) (memLp_slope C L hU b hp)
    ⟨r,hr₁,hr₂,memLp_entry C L hU b hr₃⟩).trans (mul_le_mul_right ?_ _)
  rw [slope_entry C L hU b]
  exact level_entry_le C L U _ b

/-- The bound in `L^∞` in (S) for a smooth array. -/
theorem level_bounded (hS : SobolevInput (C.spatial L) K) (h₀ : levelSize C L 6 U < ⊤)
    (h₁ : levelSize C L 6 (grad C U) < ⊤) : levelSize C L ⊤ U ≤ (Fintype.card κ : ℝ≥0∞) *
      (ENNReal.ofReal K * (levelSize C L 6 (grad C U) + levelSize C L 6 U)) := by
  refine (level_le_norms C L le_top hU).trans (sum_entries_le fun b => ?_)
  refine (hS.bounded _ (leaf_entry_smooth L hU b) (memLp_entry C L hU b h₀)
    (memLp_slope C L hU b h₁)).trans (mul_le_mul_right (add_le_add ?_ ?_) _)
  · rw [slope_entry C L hU b]
    exact level_entry_le C L U _ b
  · exact entry_norm_le C L U b

omit [Fintype κ] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] in
/-- The Laplacian of an entry on the level. -/
theorem laplacian_entry (b : κ) : laplacian (C.spatial L) (fun x => U (j x) b) =
    fun x => lapField C U (j x) b := funext fun x => laplacian_restrict C L (hU b) x

/-- The second order estimates (E2) and (E3) for a smooth array. -/
theorem level_second (hr : 1 ≤ r) (h : SecondOrderInput (C.spatial L) (spatialFrame C L) K r)
    (h₀ : levelSize C L 6 U < ⊤) (h₁ : levelSize C L 2 (grad C U) < ⊤)
    (h₂ : levelSize C L r (lapField C U) < ⊤) : levelSize C L r (jet C 2 U) ≤
      (Fintype.card κ : ℝ≥0∞) *
        (ENNReal.ofReal K * (levelSize C L r (lapField C U) + levelSize C L 2 (grad C U))) := by
  refine (level_le_entries C L hr hU _).trans (sum_entries_le fun b => ?_)
  have he : levelSize C L r (jet C 2 (entryField U b)) =
      eLpNorm (second (spatialFrame C L) fun x => U (j x) b) r (volumeMeasure (C.spatial L)) :=
    congrArg (fun u => eLpNorm u r (volumeMeasure (C.spatial L)))
      (funext fun x => (second_restrict C L (hU b) x).symm)
  refine he.trans_le ((h _ (leaf_entry_smooth L hU b) (memLp_entry C L hU b h₀)
    (memLp_slope C L hU b h₁) ?_).trans (mul_le_mul_right (add_le_add ?_ ?_) _))
  · rw [laplacian_entry C L hU b]
    exact memLp_entry C L hU.lapField b h₂
  · rw [laplacian_entry C L hU b]
    exact entry_norm_le C L _ b
  · rw [slope_entry C L hU b]
    exact level_entry_le C L U _ b

/-- The gradient estimate in item (2) of `st:fd175-1:spatial-data` for a smooth array. -/
theorem level_gradient (h : SpatialInputs (C.spatial L) (spatialFrame C L) K)
    (h₀ : levelSize C L 6 U < ⊤) (h₁ : levelSize C L 2 (grad C U) < ⊤)
    (h₂ : levelSize C L (6/5) (lapField C U) < ⊤) (h₃ : levelSize C L (3/2) (lapField C U) < ⊤) :
    levelSize C L 2 (grad C U) + levelSize C L 3 (grad C U) ≤ (Fintype.card κ : ℝ≥0∞) *
      (ENNReal.ofReal K *
        (levelSize C L (6/5) (lapField C U) + levelSize C L (3/2) (lapField C U))) := by
  refine (add_le_add (level_le_entries C L (by norm_num) hU _)
    (level_le_entries C L (by norm_num) hU _)).trans ?_
  rw [← Finset.sum_add_distrib]
  refine sum_entries_le fun b => ?_
  have hg := h.gradient _ (leaf_entry_smooth L hU b) (memLp_entry C L hU b h₀)
    (memLp_slope C L hU b h₁)
    (by rw [laplacian_entry C L hU b]; exact memLp_entry C L hU.lapField b h₂)
    (by rw [laplacian_entry C L hU b]; exact memLp_entry C L hU.lapField b h₃)
  rw [slope_entry C L hU b,slope_entry C L hU b,laplacian_entry C L hU b] at hg
  exact hg.trans (mul_le_mul_right (add_le_add (entry_norm_le C L _ b) (entry_norm_le C L _ b)) _)

end Level

end Curvature.Recovery
