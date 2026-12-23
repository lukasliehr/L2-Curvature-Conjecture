import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Equivalent norms on a Banach space

For Lemma `st:fd043-1:window-spaces`. The intrinsic norms of a leaf are norms on fixed coordinate
spaces, equivalent to the coordinate norms. `N.Space` is the same vector space with the norm `N`.
-/

noncomputable section

namespace Curvature.Coulomb.Window

/-- A norm on `E` equivalent to the given one, with one constant in both directions. -/
structure EquivalentNorm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  size : E → ℝ
  add_le : ∀ x y, size (x + y) ≤ size x + size y
  smul : ∀ (c : ℝ) x, size (c • x) = |c| * size x
  const : ℝ
  one_le : 1 ≤ const
  lower : ∀ x, ‖x‖ ≤ const * size x
  upper : ∀ x, size x ≤ const * ‖x‖

namespace EquivalentNorm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (N : EquivalentNorm E)

theorem const_pos : 0 < N.const := zero_lt_one.trans_le N.one_le

theorem nonneg (x : E) : 0 ≤ N.size x :=
  nonneg_of_mul_nonneg_right ((norm_nonneg x).trans (N.lower x)) N.const_pos

theorem eq_zero {x : E} : N.size x = 0 ↔ x = 0 := by
  refine ⟨fun h => norm_le_zero_iff.mp ((N.lower x).trans_eq (by rw [h, mul_zero])), ?_⟩
  rintro rfl
  have := N.smul 0 0
  rwa [zero_smul, abs_zero, zero_mul] at this

theorem zero : N.size 0 = 0 := N.eq_zero.mpr rfl

theorem neg (x : E) : N.size (-x) = N.size x := by
  have := N.smul (-1) x
  rwa [neg_one_smul, abs_neg, abs_one, one_mul] at this

theorem sub_le (x y : E) : N.size (x - y) ≤ N.size x + N.size y := by
  rw [sub_eq_add_neg, ← N.neg y]
  exact N.add_le _ _

theorem sub_comm (x y : E) : N.size (x - y) = N.size (y - x) := by
  rw [← N.neg, neg_sub]

theorem abs_sub_le (x y : E) : |N.size x - N.size y| ≤ N.size (x - y) := by
  have h (x y : E) : N.size x - N.size y ≤ N.size (x - y) := by
    have := N.add_le (x - y) y
    rw [sub_add_cancel] at this
    linarith
  exact abs_sub_le_iff.mpr ⟨h x y, (h y x).trans_eq (N.sub_comm y x)⟩

theorem continuous : Continuous N.size := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h : Filter.Tendsto (fun y => N.const * ‖y - x‖) (nhds x) (nhds 0) := by
    have := (((continuous_id.sub continuous_const).norm.tendsto x).const_mul N.const :
      Filter.Tendsto (fun y : E => N.const * ‖id y - x‖) _ _)
    simpa using this
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun y => (N.abs_sub_le y x).trans (N.upper _)) h

/-- The vector space `E` with the norm `N`. -/
@[nolint unusedArguments]
def Space (_ : EquivalentNorm E) : Type _ := E

instance : AddCommGroup N.Space := inferInstanceAs (AddCommGroup E)
instance : Module ℝ N.Space := inferInstanceAs (Module ℝ E)
instance : Norm N.Space := ⟨N.size⟩

theorem core : NormedSpace.Core ℝ N.Space where
  norm_nonneg := N.nonneg
  norm_smul c x := N.smul c x
  norm_triangle := N.add_le
  norm_eq_zero_iff _ := N.eq_zero

instance : NormedAddCommGroup N.Space := NormedAddCommGroup.ofCore N.core
instance : NormedSpace ℝ N.Space := NormedSpace.ofCore N.core

/-- The identity of the vector space as an isomorphism of the two normed spaces. -/
def equiv : N.Space ≃L[ℝ] E :=
  LinearEquiv.toContinuousLinearEquivOfBounds (LinearEquiv.refl ℝ E : N.Space ≃ₗ[ℝ] E)
    N.const N.const N.lower N.upper

theorem norm_equiv_symm (x : E) : ‖N.equiv.symm x‖ = N.size x := rfl

theorem norm_eq (x : N.Space) : ‖x‖ = N.size (N.equiv x) := rfl

/-- Both norms are complete together. -/
instance complete [CompleteSpace E] : CompleteSpace N.Space :=
  (completeSpace_congr (e := N.equiv.toEquiv) N.equiv.isUniformEmbedding).mpr inferInstance

/-- The restriction of a norm along a linear isometry. -/
def comap (d : F →ₗᵢ[ℝ] E) : EquivalentNorm F where
  size x := N.size (d x)
  add_le x y := by rw [map_add]; exact N.add_le _ _
  smul c x := by rw [map_smul]; exact N.smul _ _
  const := N.const
  one_le := N.one_le
  lower x := by rw [← d.norm_map x]; exact N.lower _
  upper x := by rw [← d.norm_map x]; exact N.upper _

theorem comap_size (d : F →ₗᵢ[ℝ] E) (x : F) : (N.comap d).size x = N.size (d x) := rfl

/-- The norm of an operator between two spaces with equivalent norms. -/
def conj {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (N : EquivalentNorm E)
    (N' : EquivalentNorm G) (T : E →L[ℝ] G) : N.Space →L[ℝ] N'.Space :=
  (N'.equiv.symm : G →L[ℝ] N'.Space).comp (T.comp (N.equiv : N.Space →L[ℝ] E))

theorem conj_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (N' : EquivalentNorm G) (T : E →L[ℝ] G) (x : N.Space) :
    N'.equiv (N.conj N' T x) = T (N.equiv x) := N'.equiv.apply_symm_apply _

theorem conj_norm_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (N' : EquivalentNorm G) {T : E →L[ℝ] G} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, N'.size (T x) ≤ C * N.size x) : ‖N.conj N' T‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun x => h (N.equiv x)

theorem le_of_conj {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (N' : EquivalentNorm G) (T : E →L[ℝ] G) (x : E) :
    N'.size (T x) ≤ ‖N.conj N' T‖ * N.size x :=
  (N.conj N' T).le_opNorm (N.equiv.symm x)

end EquivalentNorm
end Curvature.Coulomb.Window
