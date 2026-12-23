import Curvature.Connection.Connection
import Curvature.Connection.Equations.Derivation
import Curvature.Connection.Identities.Vacuum

/-!
# Vacuum curvature algebra

Lemma `st:connection:electric`. Pair symmetry and the vanishing Ricci trace express the matrices
`F_{0j}` through the spatial matrices `F_{su}` by a fixed linear map with coefficients `0` and `-1`.
This map commutes with the entrywise derivative along a vector field.
-/

open Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

/-- The arrays `(V_{su})` of matrices with two spatial indices. -/
abbrev SpatialArray := Fin 3 → Fin 3 → Mat

/-- The linear map `L_j` which recovers `F_{0j}` in vacuum. -/
def electricMap (j : Fin 3) : SpatialArray →ₗ[ℝ] Mat where
  toFun V := Matrix.of (Fin.cons (Fin.cons 0 fun m => -∑ p, V p j p.succ m.succ)
    fun l => Fin.cons (-∑ p, V p j p.succ l.succ) fun m => -V l m 0 j.succ)
  map_add' V W := by
    ext a b
    refine Fin.cases ?_ (fun l => ?_) a <;> refine Fin.cases ?_ (fun m => ?_) b
    · exact (add_zero _).symm
    · change -∑ p, (V p j p.succ m.succ + W p j p.succ m.succ) = -_ + -_
      rw [Finset.sum_add_distrib,neg_add]
    · change -∑ p, (V p j p.succ l.succ + W p j p.succ l.succ) = -_ + -_
      rw [Finset.sum_add_distrib,neg_add]
    · exact neg_add _ _
  map_smul' c V := by
    ext a b
    refine Fin.cases ?_ (fun l => ?_) a <;> refine Fin.cases ?_ (fun m => ?_) b
    · exact (mul_zero _).symm
    · change -∑ p, c * V p j p.succ m.succ = c * -_
      rw [← Finset.mul_sum,mul_neg]
    · change -∑ p, c * V p j p.succ l.succ = c * -_
      rw [← Finset.mul_sum,mul_neg]
    · exact (mul_neg _ _).symm

variable (j l m : Fin 3) (V : SpatialArray)

theorem electricMap_space : electricMap j V l.succ m.succ = -V l m 0 j.succ := rfl
theorem electricMap_zero : electricMap j V 0 0 = 0 := rfl
theorem electricMap_right : electricMap j V 0 m.succ = -∑ p, V p j p.succ m.succ := rfl
theorem electricMap_left : electricMap j V m.succ 0 = -∑ p, V p j p.succ m.succ := rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H}

/-- The derivative along a field commutes with the map. The array only needs smooth entries. -/
theorem electricMap_derivative [IsManifold I 1 M] (X : ∀ p : M, TangentSpace I p)
    {W : M → SpatialArray} (hW : ∀ s u a b, SmoothScalar I fun p => W p s u a b) (p : M) :
    matrix (D I X) (fun q => electricMap j (W q)) p =
      electricMap j fun s u => matrix (D I X) (fun q => W q s u) p := by
  have hs (b : Fin 3) : D I X (fun q => -∑ r, W q r j r.succ b.succ) p =
      -∑ r, D I X (fun q => W q r j r.succ b.succ) p := by
    have h := action_linear (X := X) Finset.univ (fun _ : Fin 3 => (-1:ℝ))
      (fun r => hW r j r.succ b.succ) p
    simp only [neg_one_mul,Finset.sum_neg_distrib] at h
    exact h
  ext a b
  refine Fin.cases ?_ (fun l => ?_) a <;> refine Fin.cases ?_ (fun m => ?_) b
  · exact action_const 0 p
  · exact hs m
  · exact hs l
  · have h := action_smul (X := X) (hW l m 0 j.succ) (-1) p
    simp only [neg_one_mul] at h
    exact h

namespace Setting

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    (C : Setting I g t)

/-- The spatial curvature matrices `(F_{su})_{1≤s,u≤3}`. -/
def spatialF (p : M) : SpatialArray := fun s u => C.F s.succ u.succ p

/-- `F_{0j} = L_j((F_{su}))` in vacuum. -/
theorem electric_recovery (hv : C.metric.Vacuum) (p : M) :
    C.F 0 j.succ p = electricMap j (C.spatialF p) := by
  have hr (m : Fin 3) : C.F 0 j.succ p 0 m.succ =
      -∑ r : Fin 3, C.F r.succ j.succ p r.succ m.succ := by
    have h := C.ricci_trace_F p j.succ m.succ
    have h₀ : C.metric.ricciValue p (C.e j.succ p) (C.e m.succ p) = 0 := by
      rw [SmoothMetric.ricciValue,hv p]
      rfl
    rw [h₀,Fin.sum_univ_succ] at h
    linarith
  ext a b
  refine Fin.cases ?_ (fun l => ?_) a <;> refine Fin.cases ?_ (fun m => ?_) b
  · exact C.temporal_diagonal_F p 0 j.succ
  · exact hr m
  · refine Eq.trans ?_ (hr l)
    rw [F,C.Fform_entry,C.Fform_entry,sign_zero,sign_succ,
      C.metric.four_swap_last _ _ (C.e l.succ p)]
    ring
  · change C.F 0 j.succ p l.succ m.succ = -C.F l.succ m.succ p 0 j.succ
    rw [F,F,C.Fform_entry,C.Fform_entry,sign_zero,sign_succ,C.metric.pair_symmetry]
    ring

/-- **Lemma `st:connection:electric`.** The entries of `L_j`, the recovery of `F_{0j}` and the
derivative rule for a smooth array along a smooth field. -/
theorem electric_algebra (hv : C.metric.Vacuum) :
    (∀ (j : Fin 3) (V : SpatialArray), electricMap j V 0 0 = 0 ∧
      (∀ l m : Fin 3, electricMap j V l.succ m.succ = -V l m 0 j.succ) ∧
      ∀ m : Fin 3, electricMap j V 0 m.succ = -∑ p : Fin 3, V p j p.succ m.succ ∧
        electricMap j V m.succ 0 = -∑ p : Fin 3, V p j p.succ m.succ) ∧
    (∀ (j : Fin 3) (p : M), C.F 0 j.succ p = electricMap j fun s u => C.F s.succ u.succ p) ∧
    ∀ (j : Fin 3) (V : M → SpatialArray), (∀ s u a b, SmoothScalar I fun p => V p s u a b) →
      ∀ X : ∀ p : M, TangentSpace I p, SmoothField I X → ∀ p,
        matrix (D I X) (fun q => electricMap j (V q)) p =
          electricMap j fun s u => matrix (D I X) (fun q => V q s u) p :=
  ⟨fun _ _ => ⟨rfl,fun _ _ => rfl,fun _ => ⟨rfl,rfl⟩⟩,fun j p => C.electric_recovery j hv p,
    fun j _ hV X _ p => electricMap_derivative j X hV p⟩

end Setting

end Curvature.Connection
