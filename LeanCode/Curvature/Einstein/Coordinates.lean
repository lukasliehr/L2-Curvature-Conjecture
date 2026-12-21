import Curvature.Einstein.Basic
import Curvature.Analysis.MatrixEstimates

/-!
# Independent entries and norms of symmetric coefficient matrices

For `st:einstein-a:setting`, upper-triangular entries give ten independent
real coordinates. The Euclidean entry norm includes every entry, hence
each off-diagonal coordinate twice. The surrounding matrix norm is the
operator norm throughout.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein

abbrev Upper (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

variable {n : ℕ}

def upper (i j : Fin n) : Upper n :=
  ⟨(min i j,max i j),(min_le_left _ _).trans (le_max_left _ _)⟩

theorem upper_comm (i j : Fin n) : upper i j = upper j i :=
  Subtype.ext (Prod.ext (min_comm _ _) (max_comm _ _))

theorem upper_apply (z : Sym n) (i j : Fin n) :
    z.val (min i j) (max i j) = z.val i j := by
  rcases le_total i j with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h]
    exact (Einstein.symm z).apply i j

private def entriesLinear (n : ℕ) : Sym n ≃ₗ[ℝ] (Upper n → ℝ) where
  toFun z p := z.val p.val.1 p.val.2
  invFun x := symmetric (Matrix.of fun i j => x (upper i j))
    (Matrix.IsSymm.ext fun i j => congrArg x (upper_comm j i))
  left_inv z := Subtype.ext (Matrix.ext (upper_apply z))
  right_inv x := by
    funext p
    exact congrArg x (Subtype.ext (Prod.ext (min_eq_left p.property) (max_eq_right p.property)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Independent entries with their maximum norm. -/
def independentEntries (n : ℕ) : Sym n ≃L[ℝ] (Upper n → ℝ) :=
  (entriesLinear n).toContinuousLinearEquiv

@[simp] theorem independentEntries_apply (z : Sym n) (p : Upper n) :
    independentEntries n z p = z.val p.val.1 p.val.2 := rfl

@[simp] theorem independentEntries_symm_apply (x : Upper n → ℝ) (i j : Fin n) :
    ((independentEntries n).symm x).val i j = x (upper i j) := rfl

theorem upper_card : Fintype.card (Upper 4) = 10 := by decide

def upperOrder : Fin 10 ≃ Upper 4 := (Fintype.equivFinOfCardEq upper_card).symm

def tenCoordinates : Sym 4 ≃L[ℝ] (Fin 10 → ℝ) :=
  (independentEntries 4).trans (LinearEquiv.funCongrLeft ℝ ℝ upperOrder).toContinuousLinearEquiv

def euclideanCoordinates : Sym 4 ≃L[ℝ] EuclideanSpace ℝ (Fin 10) :=
  tenCoordinates.trans (EuclideanSpace.equiv (Fin 10) ℝ).symm

@[simp] theorem tenCoordinates_apply (z : Sym 4) (i : Fin 10) :
    tenCoordinates z i = independentEntries 4 z (upperOrder i) := rfl

theorem sym_finrank : finrank ℝ (Sym 4) = 10 := by
  rw [tenCoordinates.toLinearEquiv.finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

theorem coordinates_open {V : Set (Sym 4)} (hv : IsOpen V) :
    IsOpen (euclideanCoordinates '' V) := euclideanCoordinates.isOpenMap _ hv

theorem coordinates_compact {K : Set (Sym 4)} (hk : IsCompact K) :
    IsCompact (euclideanCoordinates '' K) := hk.image euclideanCoordinates.continuous

/-- All entries are retained in the Euclidean representation. -/
def entryMap (n : ℕ) : Sym n →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => WithLp.toLp 2 fun p => z.val p.1 p.2
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

@[simp] theorem entryMap_apply (z : Sym n) (i j : Fin n) : entryMap n z (i,j) = z.val i j := rfl

theorem entryMap_injective (n : ℕ) : Function.Injective (entryMap n) := by
  intro u v he
  apply Subtype.ext
  ext i j
  exact congrArg (fun w : EuclideanSpace ℝ (Fin n × Fin n) => w (i,j)) he

def entryNorm (z : Sym n) : ℝ := ‖entryMap n z‖

/-- The subspace carrying the Euclidean metric on the complete array. -/
def entrySpace (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin n)) :=
  LinearMap.range (entryMap n).toLinearMap

def entryEquiv (n : ℕ) : Sym n ≃L[ℝ] ↥(entrySpace n) :=
  (LinearEquiv.ofInjective (entryMap n).toLinearMap (entryMap_injective n)).toContinuousLinearEquiv

@[simp] theorem entryEquiv_val (z : Sym n) : (entryEquiv n z).val = entryMap n z := rfl

@[simp] theorem norm_entryEquiv (z : Sym n) : ‖entryEquiv n z‖ = entryNorm z := rfl

theorem mem_entrySpace_iff (w : EuclideanSpace ℝ (Fin n × Fin n)) :
    w ∈ entrySpace n ↔ ∀ i j, w (i,j) = w (j,i) := by
  constructor
  · rintro ⟨z,rfl⟩ i j
    exact (Einstein.symm z).apply j i
  · intro h
    let A : Mat n := Matrix.of fun i j => w (i,j)
    have ha : A.IsSymm := Matrix.IsSymm.ext fun i j => h j i
    exact ⟨symmetric A ha,rfl⟩

theorem entryNorm_sq (z : Sym n) :
    entryNorm z ^ 2 = ∑ i, ∑ j, (z.val i j)^2 := by
  rw [entryNorm,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  rfl

theorem entryNorm_eq (z : Sym n) :
    entryNorm z = Real.sqrt (∑ i, ∑ j, (z.val i j)^2) := by
  rw [← entryNorm_sq,entryNorm,Real.sqrt_sq (norm_nonneg _)]

theorem entry_le_independent (z : Sym n) (i j : Fin n) :
    |z.val i j| ≤ ‖independentEntries n z‖ := by
  rw [← upper_apply z i j,← Real.norm_eq_abs]
  exact norm_le_pi_norm (independentEntries n z) (upper i j)

theorem matrix_entry_le (A : Mat n) (i j : Fin n) : |A i j| ≤ ‖A‖ := by
  have hh := A.l2_opNorm_mulVec (EuclideanSpace.single j 1)
  have he := (PiLp.norm_apply_le _ i).trans hh
  rw [PiLp.norm_single,norm_one,mul_one] at he
  change ‖(A *ᵥ (Pi.single j 1)) i‖ ≤ ‖A‖ at he
  rw [Matrix.mulVec_single_one,Real.norm_eq_abs] at he
  exact he

theorem independent_le_op (z : Sym n) : ‖independentEntries n z‖ ≤ ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
  intro i
  rw [independentEntries_apply,Real.norm_eq_abs]
  exact matrix_entry_le z.val _ _

theorem op_le_entryNorm (z : Sym n) : ‖z‖ ≤ entryNorm z := by
  apply le_of_sq_le_sq _ (show 0 ≤ entryNorm z from norm_nonneg _)
  rw [entryNorm_sq]
  have h := pow_le_pow_left₀ (norm_nonneg _) (opNorm_le_frobenius z.val) 2
  rw [frobenius_norm_sq] at h
  exact h

theorem entryNorm_le_independent (z : Sym n) :
    entryNorm z ≤ (n:ℝ) * ‖independentEntries n z‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [entryNorm_sq]
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ‖independentEntries n z‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (entry_le_independent z i j) 2
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem coordinates_norm (z : Sym 4) :
    ‖independentEntries 4 z‖ ≤ ‖z‖ ∧ ‖z‖ ≤ entryNorm z ∧
      entryNorm z ≤ 4 * ‖independentEntries 4 z‖ :=
  ⟨independent_le_op z, op_le_entryNorm z, by simpa using entryNorm_le_independent z⟩

def jetCoordinates : FirstJet ≃L[ℝ] (Fin 4 → Fin 10 → ℝ) :=
  ContinuousLinearEquiv.piCongrRight fun _ => tenCoordinates

@[simp] theorem jetCoordinates_apply (p : FirstJet) (i : Fin 4) :
    jetCoordinates p i = tenCoordinates (p i) := rfl

def jetEntries : FirstJet →L[ℝ] EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => WithLp.toLp 2 fun i => (p i.1).val i.2.1 i.2.2
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

@[simp] theorem jetEntries_apply (p : FirstJet) (i j k : Fin 4) :
    jetEntries p (i,j,k) = (p i).val j k := rfl

theorem jetEntries_injective : Function.Injective jetEntries := by
  intro p q he
  funext i
  apply Subtype.ext
  ext j k
  exact congrArg (fun w : EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4) => w (i,j,k)) he

def jetNorm (p : FirstJet) : ℝ := ‖jetEntries p‖

def jetSpace : Submodule ℝ (EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4)) :=
  LinearMap.range jetEntries.toLinearMap

def jetEquiv : FirstJet ≃L[ℝ] ↥jetSpace :=
  (LinearEquiv.ofInjective jetEntries.toLinearMap jetEntries_injective).toContinuousLinearEquiv

@[simp] theorem jetEquiv_val (p : FirstJet) : (jetEquiv p).val = jetEntries p := rfl

@[simp] theorem norm_jetEquiv (p : FirstJet) : ‖jetEquiv p‖ = jetNorm p := rfl

theorem firstJet_finrank : finrank ℝ FirstJet = 40 := by
  rw [jetCoordinates.toLinearEquiv.finrank_eq,Module.finrank_pi_fintype]
  simp [Module.finrank_fintype_fun_eq_card]

theorem jetNorm_sq (p : FirstJet) : jetNorm p ^ 2 = ∑ i, entryNorm (p i) ^ 2 := by
  rw [jetNorm,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,entryNorm_sq]
  rfl

theorem jetNorm_eq (p : FirstJet) :
    jetNorm p = Real.sqrt (∑ i, ∑ j, ∑ k, ((p i).val j k)^2) := by
  simp_rw [← entryNorm_sq]
  rw [← jetNorm_sq,jetNorm,Real.sqrt_sq (norm_nonneg _)]

end Curvature.Einstein
