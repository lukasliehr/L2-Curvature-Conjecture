import Curvature.Sharp.Frame

/-!
# Parallel projections on finite tensor lists

For `st:ff110-1:data` retain the component word of every full tensor,
with a separate finite index for the orthogonal summands. Complex
summands are split into two real copies before this list is formed.
The connection in each summand is the actual frame derivative.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sharp.Frame (Leaf ListSpace Word components)

variable {ι : Type*} [Fintype ι] {K : ℝ}

abbrev Ambient (p q : ι → ℕ) := PiLp 2 (fun i => ListSpace (p i + q i))

abbrev Full (p q : ι → ℕ) := ∀ i, Tensor X (p i) (q i)

def derivative (L : Leaf K) (p q : ι → ℕ) (u : X → Ambient p q) (x v : X) : Ambient p q :=
  WithLp.toLp 2 fun i => L.derivative (fun y => u y i) x v

omit [Fintype ι] in
theorem derivative_apply (L : Leaf K) (p q : ι → ℕ) (u : X → Ambient p q) (x v : X) (i : ι) :
    derivative L p q u x v i = L.derivative (fun y => u y i) x v := rfl

theorem dimension (p q : ι → ℕ) :
    finrank ℝ (Ambient p q) = ∑ i, 2 ^ (p i + q i) := by
  rw [(WithLp.linearEquiv 2 ℝ (∀ i, ListSpace (p i + q i))).finrank_eq,Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ =>
    finrank_euclideanSpace.trans (Sharp.Frame.word_count _)

/-- Spatial parallelism is formulated on full smooth lists. Since
the frame maps are smooth with smooth inverses this is the slot rule
for the orthogonal bundle projection. -/
structure Projection (L : Leaf K) (p q : ι → ℕ) where
  P : X → Ambient p q →L[ℝ] Ambient p q
  smooth : ContDiff ℝ ∞ P
  idem : ∀ x u, P x (P x u) = P x u
  symm : ∀ x u v, ⟪P x u,v⟫_ℝ = ⟪u,P x v⟫_ℝ
  parallel : ∀ u, ContDiff ℝ ∞ u → ∀ x v,
    derivative L p q (fun y => P y (u y)) x v = P x (derivative L p q u x v)

namespace Projection

variable {p q : ι → ℕ} {L : Leaf K} (R : Projection L p q)

def full (L : Leaf K) (p q : ι → ℕ) : Projection L p q where
  P _ := ContinuousLinearMap.id ℝ _
  smooth := contDiff_const
  idem _ _ := rfl
  symm _ _ _ := rfl
  parallel _ _ _ _ := rfl

theorem norm_le (x : X) (u : Ambient p q) : ‖R.P x u‖ ≤ ‖u‖ := by
  have he : ⟪R.P x u,R.P x u⟫_ℝ = ⟪u,R.P x u⟫_ℝ :=
    (R.symm x u (R.P x u)).trans (by rw [R.idem])
  have hh := real_inner_le_norm u (R.P x u)
  rw [← he,real_inner_self_eq_norm_sq] at hh
  nlinarith only [hh,sq_nonneg (‖R.P x u‖ - ‖u‖),norm_nonneg u,norm_nonneg (R.P x u)]

theorem project_smooth {u : X → Ambient p q} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun x => R.P x (u x)) := R.smooth.clm_apply hu

theorem project_compact {u : X → Ambient p q} (hu : HasCompactSupport u) :
    HasCompactSupport (fun x => R.P x (u x)) := by
  apply hu.mono
  apply Function.support_subset_iff'.mpr
  intro x hx
  rw [Function.notMem_support.mp hx,map_zero]

theorem contract_derivative {u : X → Ambient p q} (hu : ContDiff ℝ ∞ u) (x v : X) :
    ‖derivative L p q (fun y => R.P y (u y)) x v‖ ≤ ‖derivative L p q u x v‖ := by
  rw [R.parallel u hu]
  exact R.norm_le _ _

def fibre (x : X) : Submodule ℝ (Ambient p q) := LinearMap.range (R.P x).toLinearMap

theorem mem {x : X} {u : Ambient p q} : u ∈ R.fibre x ↔ R.P x u = u :=
  ⟨by rintro ⟨v,rfl⟩; exact R.idem x v,fun h => ⟨u,h⟩⟩

def project (x : X) : Ambient p q →L[ℝ] R.fibre x :=
  (R.P x).codRestrict _ (fun u => R.mem.mpr (R.idem x u))

theorem project_val (x : X) (u : Ambient p q) : (R.project x u).val = R.P x u := rfl

theorem project_subtype (x : X) (u : R.fibre x) : R.project x u.val = u :=
  Subtype.ext (R.mem.mp u.property)

theorem adjoint (x : X) (u : R.fibre x) (v : Ambient p q) :
    ⟪u.val,v⟫_ℝ = ⟪u,R.project x v⟫_ℝ :=
  (congrArg (fun w => ⟪w,v⟫_ℝ) (R.mem.mp u.property).symm).trans (R.symm x u.val v)

end Projection
end Curvature.Optical.Massive
