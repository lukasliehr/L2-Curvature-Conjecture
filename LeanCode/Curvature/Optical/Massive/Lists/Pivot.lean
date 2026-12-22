import Curvature.Optical.Massive.Lists.Graph

/-!
# The orthogonal subbundle pivot

A section belongs to the subbundle exactly when the pointwise
projection fixes it almost everywhere. Orthogonal projection to
this closed subspace agrees with the given fibre adjoint.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.Projection
open Sharp (X)
open Sharp.Frame (Leaf)
open Sobolev (L2Class)

variable {ι : Type*} [Fintype ι] {K : ℝ} {p q : ι → ℕ} {L : Leaf K} (R : Projection L p q)

theorem project_mem (u : FullPivot L p q) :
    MemLp (fun x => R.P x (u x)) 2 L.P.μ := by
  have hc : Continuous (fun z : X × Ambient p q => R.P z.1 z.2) :=
    (R.smooth.continuous.comp continuous_fst).clm_apply continuous_snd
  exact (Lp.memLp u).mono
    (hc.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk (Lp.memLp u).1))
    (.of_forall fun x => R.norm_le x _)

def projectLinear : FullPivot L p q →ₗ[ℝ] FullPivot L p q where
  toFun u := (R.project_mem u).toLp _
  map_add' u v := by
    apply Lp.ext
    refine (R.project_mem _).coeFn_toLp.trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    filter_upwards [Lp.coeFn_add u v,(R.project_mem u).coeFn_toLp,
      (R.project_mem v).coeFn_toLp] with x he hu hv
    rw [Pi.add_apply,hu,hv,he,Pi.add_apply,map_add]
  map_smul' c u := by
    apply Lp.ext
    refine (R.project_mem _).coeFn_toLp.trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
    filter_upwards [Lp.coeFn_smul c u,(R.project_mem u).coeFn_toLp] with x he hu
    rw [Pi.smul_apply,hu,he,Pi.smul_apply,map_smul,RingHom.id_apply]

theorem project_bound (u : FullPivot L p q) : ‖R.projectLinear u‖ ≤ ‖u‖ :=
  Lp.norm_le_norm_of_ae_le ((R.project_mem u).coeFn_toLp.mono fun x hx =>
    (congrArg norm hx).trans_le (R.norm_le x _))

def onPivot : FullPivot L p q →L[ℝ] FullPivot L p q :=
  R.projectLinear.mkContinuous 1 fun u => (R.project_bound u).trans_eq (one_mul _).symm

theorem onPivot_ae (u : FullPivot L p q) :
    ⇑(R.onPivot u) =ᵐ[L.P.μ] fun x => R.P x (u x) := (R.project_mem u).coeFn_toLp

theorem onPivot_idem (u : FullPivot L p q) : R.onPivot (R.onPivot u) = R.onPivot u := by
  apply Lp.ext
  filter_upwards [R.onPivot_ae u,R.onPivot_ae (R.onPivot u)] with x he hh
  rw [hh,he,R.idem]

def Pivot : Submodule ℝ (FullPivot L p q) :=
  (R.onPivot - ContinuousLinearMap.id ℝ _).ker

theorem mem_pivot (u : FullPivot L p q) : u ∈ R.Pivot ↔ R.onPivot u = u :=
  sub_eq_zero

theorem pivot_iff (u : FullPivot L p q) : u ∈ R.Pivot ↔ ∀ᵐ x ∂L.P.μ, u x ∈ R.fibre x := by
  rw [R.mem_pivot]
  constructor
  · intro h
    have he := R.onPivot_ae u
    rw [h] at he
    exact he.mono fun _ hx => R.mem.mpr hx.symm
  · intro h
    exact Lp.ext ((R.onPivot_ae u).trans (h.mono fun _ hx => R.mem.mp hx))

theorem pivot_closed : IsClosed (R.Pivot : Set (FullPivot L p q)) :=
  (R.onPivot - ContinuousLinearMap.id ℝ _).isClosed_ker

instance pivot_complete : CompleteSpace R.Pivot := R.pivot_closed.completeSpace_coe

def restrictPivot : FullPivot L p q →L[ℝ] R.Pivot :=
  R.onPivot.codRestrict _ (fun u => (R.mem_pivot _).mpr (R.onPivot_idem u))

theorem restrictPivot_bound (u : FullPivot L p q) : ‖R.restrictPivot u‖ ≤ ‖u‖ :=
  R.project_bound u

theorem restrictPivot_subtype (u : R.Pivot) : R.restrictPivot u.val = u :=
  Subtype.ext ((R.mem_pivot _).mp u.property)

theorem pivot_adjoint (u : R.Pivot) (v : FullPivot L p q) :
    ⟪u.val,v⟫_ℝ = ⟪u,R.restrictPivot v⟫_ℝ := by
  change ⟪u.val,v⟫_ℝ = ⟪u.val,R.onPivot v⟫_ℝ
  rw [L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(R.pivot_iff _).mp u.property,R.onPivot_ae v] with x hu hv
  rw [hv,← R.symm,R.mem.mp hu]

end Curvature.Optical.Massive.Projection
