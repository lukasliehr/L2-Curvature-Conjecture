import Curvature.Einstein.BottomConstraints.Gauss
import Curvature.Einstein.BottomConstraints.Slices

/-!
# Vacuum data on the bottom face of a normal slab

Lemma 27.61 (`st:fd029-7:bottom-constraints`). Use the linear embedding
of the initial spatial patch into each ambient germ. The induced form
and the signed second form use the original fields, including the time
derivative taken within the interval. The constraints hold without
any condition on the trace of the second form.
-/

open Filter Module Set
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.BottomConstraints

open CanonicalData (sliceIn sliceIn_axis)
open Sobolev (axis)
open RicciCoordinates (field)

variable {s : ℝ} {U : Set SpatialVector} {n : X → ℝ} {g : X → Sym 3} {x : SpatialVector}

namespace NormalExtension

private theorem patch (A : NormalExtension s U n g) (d : Data s U n g) :
    ConstraintFields.Patch (U ∩ sliceIn ⁻¹' A.V) (induced g) (initial (domain s U) n g) :=
  ⟨d.openSet.inter (A.openSet.preimage sliceIn.continuous),
    fun i j => (d.patch.metric i j).mono inter_subset_left,
    fun i j => (d.patch.second i j).mono inter_subset_left,
    fun y hy => d.patch.positive y hy.1,fun y hy => d.patch.symmetric y hy.1⟩

def surface (A : NormalExtension s U n g) (d : Data s U n g) :
    Hypersurface.Slice SpatialVector X where
  U := U ∩ sliceIn ⁻¹' A.V
  V := A.V
  L := sliceIn
  g := ambient A.N A.G
  h := field (induced g)
  N := normal n ∘ sliceIn
  ε := -1
  sign := by norm_num
  codim := by simp [SpatialVector,X,Sobolev.Domain]
  ambient := A.metric
  metric := (A.patch d).chart
  maps := fun _ h => h.2
  injective := CanonicalData.slice_injective
  positive := by
    intro y hy v hv
    have h := (d.patch.positive y hy.1).dotProduct_mulVec_pos
      (show v.ofLp ≠ 0 from fun e => hv (WithLp.ofLp_injective 2 e))
    rw [star_trivial] at h
    rw [field,RicciCoordinates.form_apply]
    simpa only [dotProduct,Matrix.mulVec,Finset.mul_sum,mul_left_comm] using h
  smooth := d.normal_smooth.comp sliceIn.contDiff.contDiffOn fun _ hy => d.bottom hy.1
  unit := by
    intro y hy
    rw [A.agree ⟨d.bottom hy.1,hy.2⟩]
    exact normal_unit g (d.positive _ (d.bottom hy.1))
  normal := by
    intro y hy
    rw [A.agree ⟨d.bottom hy.1,hy.2⟩]
    exact normal_orthogonal _ _ _
  induced := by
    intro y hy v w
    rw [A.agree ⟨d.bottom hy.1,hy.2⟩]
    exact (ambient_spatial n g _ v w).symm

theorem second (A : NormalExtension s U n g) (d : Data s U n g)
    (hx : x ∈ (A.surface d).U) (i j : Fin 3) :
    (A.surface d).b x (axis i) (axis j) = initial (domain s U) n g x i j := by
  rw [Hypersurface.Slice.b_apply,Hypersurface.Slice.normalD_apply,Hypersurface.Slice.along]
  change -1 * ambient A.N A.G (sliceIn x) (fderiv ℝ (normal n ∘ sliceIn) x (axis i) +
    Chart.christoffel (ambient A.N A.G) (sliceIn x) (sliceIn (axis i)) (normal n (sliceIn x)))
      (sliceIn (axis j)) = _
  rw [sliceIn_axis,sliceIn_axis,neg_one_mul]
  exact (d.second_form A.metric A.agree (left_mem_Icc.mpr d.duration.le) hx.1 hx.2 i j).symm

theorem form_eq (A : NormalExtension s U n g) (d : Data s U n g) :
    EqOn (A.surface d).b (field (initial (domain s U) n g)) (A.surface d).U := by
  intro y hy
  apply ContinuousLinearMap.coe_injective
  apply (RicciCoordinates.basis 3).ext
  intro i
  apply ContinuousLinearMap.coe_injective
  apply (RicciCoordinates.basis 3).ext
  intro j
  simp only [RicciCoordinates.basis_apply]
  exact (A.second d hy i j).trans (RicciCoordinates.form_axis _ i j).symm

end NormalExtension

theorem Data.constraints (d : Data s U n g) :
    ConstraintFields.Vacuum U (induced g) (initial (domain s U) n g) := by
  intro y hy
  obtain ⟨A,hv⟩ := d.extension (d.bottom hy)
  exact slice_constraints (S := A.surface d) (A.patch d) rfl rfl (A.form_eq d)
    (x := y) ⟨hy,hv⟩ (A.ricci d ⟨d.bottom hy,hv⟩)

/-- In particular take `U` to be the spatial ball of radius two. -/
theorem bottom_constraints (d : Data s U n g) :
    ConstraintFields.Patch U (induced g) (initial (domain s U) n g) ∧
    ConstraintFields.Vacuum U (induced g) (initial (domain s U) n g) ∧
    ∀ x ∈ U, ∃ S : Hypersurface.Slice SpatialVector X, x ∈ S.U ∧ S.U ⊆ U ∧
      S.L = sliceIn ∧ S.ε = -1 ∧ EqOn S.g (ambient n g) (domain s U ∩ S.V) ∧
      S.h = field (induced g) ∧ S.N = normal n ∘ sliceIn ∧
      EqOn S.b (field (initial (domain s U) n g)) S.U := by
  refine ⟨d.patch,d.constraints,fun y hy => ?_⟩
  obtain ⟨A,hv⟩ := d.extension (d.bottom hy)
  exact ⟨A.surface d,⟨hy,hv⟩,inter_subset_left,rfl,rfl,A.agree,rfl,rfl,A.form_eq d⟩

end Curvature.Einstein.BottomConstraints
