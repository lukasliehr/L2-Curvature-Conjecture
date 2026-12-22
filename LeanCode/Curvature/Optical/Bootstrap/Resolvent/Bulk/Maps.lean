import Curvature.Optical.Bootstrap.Resolvent.Bulk.Joint
import Curvature.Optical.Massive.Arrays.Time.Map

/-!
# Constant maps on the joint Fourier sums

For `st:fd112-2:resolvent` the real maps also act on complex block
spaces by restriction of scalars. Apply each map on the Borel
representative, so the projected field belongs to its prescribed
constant fibre even on exceptional spatial slices.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X Cutoff slab realProject)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Massive (Xq Xq_eq realX Z T_two)
open Massive.EnergyProduct (restrict)
open Massive.Besov (Bulk mem_admissible)
open Fourier.ProductL2 (slice slice_of_ae)

variable {s : ℝ} {V Y : Type*} [NormedAddCommGroup V] [NormedAddCommGroup Y]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

section Real
variable [NormedSpace ℝ V] [NormedSpace ℝ Y]

theorem bulk_slice_map (J : V →L[ℝ] Y) (u : Bulk s V) :
    slice volume (J.compLpL 2 _ u) =ᵐ[intervalMeasure s]
      fun t => J.compLpL 2 volume (slice volume u t) := by
  filter_upwards [Measure.ae_ae_eq_curry_of_prod (J.coeFn_compLpL u),
    (mem_admissible (Lp.memLp u)).two rfl] with t ht hu
  exact slice_of_ae (ht.trans ((hu.symm.fun_comp J).trans (J.coeFn_compLpL _).symm))

theorem slab_slice_map (J : V →L[ℝ] Y) (u : Slab s V) :
    (fun t : Time s => slice volume (J.compLpL 2 _ u) t.val) =ᵐ[intervalMeasure s]
      fun t => J.compLpL 2 volume (slice volume u t.val) := by
  refine (joint_slice _).symm.trans ?_
  rw [joint_compLpL]
  exact (bulk_slice_map J _).trans ((joint_slice u).fun_comp (J.compLpL 2 volume))

def projected (π : V →L[ℝ] Y) (u : Bulk s V) (z : ℝ × X) : Y := π ((joint s V).symm u z)

theorem projected_borel (π : V →L[ℝ] Y) (u : Bulk s V) :
    StronglyMeasurable (projected π u) :=
  π.continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable ((joint s V).symm u))

theorem projected_mem (π : V →L[ℝ] Y) (u : Bulk s V) :
    MemLp (projected π u) 2 (slab s) :=
  (Lp.memLp ((joint s V).symm u)).continuousLinearMap_comp π

theorem projected_ae (π : V →L[ℝ] Y) (u : Bulk s V) :
    ⇑(π.compLpL 2 _ ((joint s V).symm u)) =ᵐ[slab s] projected π u :=
  π.coeFn_compLpL _

theorem projected_toLp (π : V →L[ℝ] Y) (u : Bulk s V) :
    (projected_mem π u).toLp _ = π.compLpL 2 _ ((joint s V).symm u) :=
  Lp.ext ((projected_mem π u).coeFn_toLp.trans (projected_ae π u).symm)

theorem joint_projected (π : V →L[ℝ] Y) (u : Bulk s V) :
    joint s Y ((projected_mem π u).toLp _) = π.compLpL 2 _ u := by
  rw [projected_toLp,joint_compLpL,LinearIsometryEquiv.apply_symm_apply]

end Real

theorem bulk_slice_add (u v : Bulk s V) :
    slice volume (u + v : Bulk s V) =ᵐ[intervalMeasure s]
      fun t => slice volume u t + slice volume v t := by
  filter_upwards [Measure.ae_ae_eq_curry_of_prod (Lp.coeFn_add u v),
    (mem_admissible (Lp.memLp u)).two rfl,(mem_admissible (Lp.memLp v)).two rfl]
    with t ht hu hv
  exact slice_of_ae (ht.trans ((hu.add hv).symm.trans (Lp.coeFn_add _ _).symm))

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] (χ : Cutoff)

theorem bulk_Xq_add (u v : Bulk s V) :
    Xq χ .two (u+v : Bulk s V) ≤ Xq χ .two u + Xq χ .two v := by
  have hm (w : Bulk s V) (j : ℕ) :
      AEStronglyMeasurable (fun t => realProject χ j (slice volume w t)) (intervalMeasure s) :=
    aestronglyMeasurable_of_completion (μ := intervalMeasure s)
      ((mem_admissible (Lp.memLp w)).real_project χ j).aestronglyMeasurable
  rw [Xq_eq χ (mem_admissible (Lp.memLp (u+v))),
    Xq_eq χ (mem_admissible (Lp.memLp u)),Xq_eq χ (mem_admissible (Lp.memLp v)),
    realX,realX,realX,Z,Z,Z,← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [T_two,T_two,T_two,eLpNorm_enorm,eLpNorm_enorm,eLpNorm_enorm]
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_add_le (hm u i) (hm v i) (by norm_num))
  filter_upwards [bulk_slice_add u v] with t ht
  simp only [ht,map_add,Pi.add_apply]

theorem bulk_Xq_map (J : V →L[ℝ] Y) (u : Bulk s V) :
    Xq χ .two (J.compLpL 2 _ u) ≤ ‖J‖ₑ * Xq χ .two u := by
  have hu := mem_admissible (Lp.memLp u)
  rw [bulk_Xq_congr χ (Lp.memLp (J.compLpL 2 _ u)) (J.coeFn_compLpL u),Xq_eq χ hu]
  erw [Xq_eq χ (hu.map J)]
  exact Massive.Arrays.realX_map χ J _

theorem projected_Xq (π : V →L[ℝ] Y) (u : Bulk s V) :
    Xq χ .two (restrict s (projected π u)) ≤ ‖π‖ₑ * Xq χ .two u := by
  rw [← joint_toLp_Xq χ (projected_mem π u),joint_projected]
  exact bulk_Xq_map χ π u

end Curvature.Optical.Bootstrap.Resolvent
