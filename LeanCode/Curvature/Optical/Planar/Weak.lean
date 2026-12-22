import Curvature.Optical.Planar.Weak.Moving

/-!
# Finite planar bulk data

For (N3) of `st:planar:norms`, all three lists are square integrable
for coordinate product measure. Neither a density derivative bound nor
an initial-trace assumption enters this definition. The two derivative
fields are determined up to equality almost everywhere.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Planar.Geometry

open Sharp (X openSlab slab)
open Sharp.Frame (basis Word ListSpace Smooth SlabField spatialGradient)
open Sobolev (HasWeakDeriv)

variable {K T : ℝ} {p q : ℕ}

/-- Square integrability in the moving norm suffices for all the
coordinate products in the weak formulas. The transition need only
be bounded on compact subsets of the test domain. -/
theorem local_of_entries (A : Geometry K T) {F : SlabField p q}
    (hf : MemLp (A.entries F) 2 (slab T)) :
    LocallyIntegrableField volume (openSlab T) F := by
  rw [Sharp.slab_open] at hf
  have hh (i : Word p) (j : Word q) :
      LocallyIntegrableOn (fun z : Base => Tensor.components (A.e z.1 z.2) p q (F z) (i,j))
        (openSlab T) volume := by
    have hi := locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hf.eval_piLp (Fin.append i j)).locallyIntegrable (by norm_num))
    simpa only [entries,Sharp.Frame.components_append] using hi
  intro i j
  simp_rw [fun z : Base => Tensor.components_transition (A.e z.1 z.2) basis (F z) i j]
  refine (locallyIntegrableOn_iff (openSlab T).isOpen.isLocallyClosed).mpr ?_
  intro C hC hc
  refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ?_
  have h₁ : ContinuousOn (fun z : Base =>
      ∏ a, Tensor.transition (A.e z.1 z.2) basis (i a) (k a)) (strip T) :=
    continuousOn_finsetProd _ fun a _ => (A.smooth_transition (i a) (k a)).continuousOn
  have h₂ : ContinuousOn (fun z : Base =>
      ∏ a, Tensor.transition basis (A.e z.1 z.2) (l a) (j a)) (strip T) :=
    continuousOn_finsetProd _ fun a _ => (A.smooth_dual (l a) (j a)).continuousOn
  exact ((hh k l).integrableOn_compact_subset hC hc).continuousOn_smul
    ((h₁.mul h₂).mono (hC.trans open_subset)) hc

structure Bulk (A : Geometry K T) (F : SlabField p q) where
  dt : SlabField p q
  dx : SlabField p (q+1)
  time_weak : WeakTime T A.B F dt
  space_weak : WeakSpace T A.P F dx
  value_mem : MemLp (A.entries F) 2 (slab T)
  time_mem : MemLp (A.entries dt) 2 (slab T)
  space_mem : MemLp (A.entries dx) 2 (slab T)

namespace Bulk

variable {A : Geometry K T} {F : SlabField p q} (u : A.Bulk F)

theorem unique (v : A.Bulk F) : u.dt =ᵐ[slab T] v.dt ∧ u.dx =ᵐ[slab T] v.dx :=
  ⟨u.time_weak.unique v.time_weak,u.space_weak.unique v.space_weak⟩

theorem classical (hf : Smooth T F) :
    u.dt =ᵐ[slab T] A.Dt F ∧ u.dx =ᵐ[slab T]
      fun z => spatialGradient (A.P z.1) (fun y => F (z.1,y)) z.2 :=
  ⟨u.time_weak.unique (A.weakTime_classical hf),u.space_weak.unique (A.weakSpace_classical hf)⟩

theorem weak_entries :
    HasWeakDeriv volume (openSlab T) [(1,0)] (A.entries F) (A.entries u.dt) :=
  A.weak_time_entries u.time_weak

end Bulk
end Curvature.Optical.Planar.Geometry
