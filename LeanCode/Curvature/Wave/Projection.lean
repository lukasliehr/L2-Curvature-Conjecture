import Curvature.Wave.Projection.Bounds
import Curvature.Wave.SobolevEnergy.Derivative

/-!
# Real Euclidean frequency projection

`st:wave:projection`. The unweighted frequency representative is shared
between orders. Hence the projection on physical real L² agrees with
the Sobolev projections and commutes with every weak partial in L².
See `project_norm`, `projectGain_norm` and `project_tail` for the sharp bounds.
-/

open Filter MeasureTheory FourierTransform
open scoped RealInnerProductSpace
noncomputable section

namespace Curvature.Wave
open Sobolev

variable {d q : ℕ} {s : ℝ}

/-- Projection in physical real L² via the Fourier realization at zero. -/
def projection (N : ℕ) {d q : ℕ} : L d q →L[ℝ] L d q :=
  let Z := Hs.realZeroEquiv d (Eucl q)
  Z.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((project N 0).comp Z.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem projection_selfAdjoint (N : ℕ) :
    IsSelfAdjoint (projection (d := d) (q := q) N) := by
  apply LinearMap.IsSymmetric.isSelfAdjoint
  intro u v
  let Z := Hs.realZeroEquiv d (Eucl q)
  change ⟪Z (project N 0 (Z.symm u)), v⟫ = ⟪u, Z (project N 0 (Z.symm v))⟫
  simpa only [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply] using
    show ⟪Z (project N 0 (Z.symm u)), Z (Z.symm v)⟫ =
        ⟪Z (Z.symm u), Z (project N 0 (Z.symm v))⟫ from by
      rw [Z.inner_map_map, Z.inner_map_map, project_symmetric]

theorem projection_norm (N : ℕ) (u : L d q) : ‖projection N u‖ ≤ ‖u‖ := by
  let Z := Hs.realZeroEquiv d (Eucl q)
  change ‖Z (project N 0 (Z.symm u))‖ ≤ ‖u‖
  rw [Z.norm_map]
  exact (project_norm N _).trans_eq (Z.symm.norm_map u)

private theorem physical_frequency (hs : 0 ≤ s) (u : H d q s) :
    (𝓕 (embedL2 (Hs.realPhysical hs u)) : L2Class d (Complexified (Eucl q))) =ᵐ[volume]
      u.val.frequency := by
  rw [Hs.embedL2_realPhysical]
  exact Hs.fourier_physical hs u.val

theorem projection_fourier (N : ℕ) (u : L d q) :
    (𝓕 (embedL2 (projection N u)) : L2Class d (Complexified (Eucl q))) =ᵐ[volume]
      fun ξ => if weight ξ ≤ N then (𝓕 (embedL2 u) : L2Class d (Complexified (Eucl q))) ξ
        else 0 := by
  let Z := Hs.realZeroEquiv d (Eucl q)
  let v := Z.symm u
  have he : Hs.realPhysical le_rfl v = u := Z.apply_symm_apply u
  have h := physical_frequency le_rfl v
  rw [he] at h
  refine ((physical_frequency le_rfl (project N 0 v)).trans (project_frequency N v)).trans ?_
  filter_upwards [h] with ξ hξ
  rw [Projection.cutoff, hξ]

/-- Every realization at nonnegative order has the same physical projection. -/
theorem project_physical (N : ℕ) (hs : 0 ≤ s) (u : H d q s) :
    Hs.realPhysical hs (project N s u) = projection N (Hs.realPhysical hs u) := by
  apply embedL2_injective
  apply (Lp.fourierTransformₗᵢ (Domain d) (Complexified (Eucl q))).injective
  apply Lp.ext
  refine ((physical_frequency hs (project N s u)).trans (project_frequency N u)).trans
    (EventuallyEq.trans ?_ (projection_fourier N _).symm)
  filter_upwards [physical_frequency hs u] with ξ hξ
  rw [Projection.cutoff, hξ]

theorem project_value (N : ℕ) (u : H d q 1) :
    value (project N 1 u) = projection N (value u) := project_physical N zero_le_one u

/-- Commutation on the maximal domain of each Cartesian derivative. -/
theorem projection_partial (N : ℕ) {α : MultiIndex d} {u v : L d q}
    (hd : HasWeakPartial ⊤ α u v) :
    HasWeakPartial ⊤ α (projection N u) (projection N v) := by
  rw [real_weakPartial_fourier] at hd ⊢
  filter_upwards [projection_fourier N v, projection_fourier N u, hd] with ξ hv hu hξ
  rw [hv, hu, hξ]
  split <;> simp

/-- The order-m assertion, with a square-integrable representative of
each derivative and equality of the projected weak derivative. -/
theorem project_partial (N m : ℕ) (u : H d q m) {α : MultiIndex d}
    (ha : (∑ i, α i) ≤ m) :
    ∃ v : L d q, HasWeakPartial ⊤ α (Hs.realPhysical (Nat.cast_nonneg m) u) v ∧
      HasWeakPartial ⊤ α (Hs.realPhysical (Nat.cast_nonneg m) (project N m u)) (projection N v) := by
  have h := (Hs.mem_real_integer_iff m _).mp ⟨u, rfl⟩
  obtain ⟨v,hv⟩ := h α (mem_indices.mpr ha)
  rw [project_physical]
  exact ⟨v,hv,projection_partial N hv⟩

theorem weakD_project (N : ℕ) (j : Fin d) (u : H d q 1) :
    weakD j (project N 1 u) = projection N (weakD j u) := by
  have h := weakD_spec j u
  have he := List.perm_singleton.mp (single_coordinate_perm j).symm
  rw [← he] at h
  have hh := projection_partial (α := Pi.single j 1) N h
  rw [HasWeakPartial, he, ← project_value] at hh
  apply Lp.ext
  simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
    (weakD_spec j (project N 1 u)).unique hh

end Curvature.Wave
