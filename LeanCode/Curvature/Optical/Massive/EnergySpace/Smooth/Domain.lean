import Curvature.Optical.Massive.EnergySpace.Smooth.Gradient
import Curvature.Optical.Massive.EnergySpace.Transfer

/-!
# Smooth fields of finite bulk energy

Neither bulk definition requires finite cap size. Recover the
Euclidean derivative using the uniform spatial estimate. Conversely,
recover the covariant derivative from the flat slab gradient.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real ContDiff
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace.Smooth

open Sharp (X time slab openSlab RealEnergy)
open Sharp.Frame (Leaf Slab ListSpace Word SlabField spatialField)
open Sharp.Euclidean (InEnergy)
open Sobolev (L2Class Hs Gradient axis)

variable {s K : ℝ} (P : Planar.Geometry K s) {p q : ℕ} {F : SlabField p q}
    (hρ : P.Density) (hf : Sharp.Frame.Smooth s F)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

include hρ hf

theorem finite_rows (d : P.Bulk F) : MemLp (rows P F) 2 (slab s) := by
  have hh : P.two (spatialField (P.toSlab hρ) F) < ⊤ :=
    ((P.two_congr (d.classical hf).2).symm.trans (P.two_eq d.dx)).trans_lt d.space_mem.2
  exact ⟨rows_measurable P hf,(row_size P hρ hf).1.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh)⟩

theorem to_flat (d : P.Bulk F) : InEnergy s (P.entries F) := by
  have hg := (correction P (p+q)).recover d.value_mem (finite_rows P hρ hf d) (weak P hf)
  exact (Sharp.Euclidean.inEnergy_iff P.time.1).mpr
    ⟨d.value_mem,_,_,d.time_mem,hg.mem,d.weak_entries,(slice_iff d.value_mem hg.mem).mp hg⟩

theorem from_flat {u : RealEnergy s (ListSpace (p+q))} (he : u.v =ᵐ[slab s] P.entries F) :
    Nonempty (P.Bulk F) := by
  let A := correction P (p+q)
  have hv := u.v_mem.ae_eq he
  have hg := u.sliceGradient.congr he EventuallyEq.rfl
  obtain ⟨hm,hw,_⟩ := A.forward hv hg
  have heq : A.covariant (P.entries F) u.dx =ᵐ[slab s] rows P F := by
    have hh (i : Fin 2) := (hw i).unique (weak P hf i)
    simp_rw [← Sharp.slab_open] at hh
    filter_upwards [ae_all_iff.mpr hh] with z hz
    have ha : A.covariant (P.entries F) u.dx z + A.apply (P.entries F) z =
        rows P F z + A.apply (P.entries F) z := PiLp.ext (fun i => hz i)
    exact add_right_cancel ha
  have ht : u.dt =ᵐ[slab s] P.entries (P.Dt F) := by
    rw [Sharp.slab_open] at he ⊢
    exact u.time_weak.eq_of_source (P.weak_time_entries (P.weakTime_classical hf)) he
  exact ⟨⟨P.Dt F,spatialField (P.toSlab hρ) F,P.weakTime_classical hf,
    P.weakSpace_classical hf,hv,u.dt_mem.ae_eq ht,
    P.mem_of_two ((P.toSlab hρ).smooth_gradient hf)
      ((row_size P hρ hf).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (hm.ae_eq heq).2))⟩⟩

theorem domain : Nonempty (P.Bulk F) ↔ InEnergy s (P.entries F) := by
  constructor
  · rintro ⟨d⟩
    exact to_flat P hρ hf d
  rintro ⟨u,he⟩
  exact from_flat P hρ hf he.symm

omit hρ hf in
theorem time_eq (d : P.Bulk F) {u : RealEnergy s (ListSpace (p+q))}
    (he : u.v =ᵐ[slab s] P.entries F) :
    eLpNorm u.dt 2 (slab s) = P.two d.dt ∧ u.value 0 = d.value 0 := by
  refine ⟨?_,((timeValue u).congr he).unique d.timeValue P.time.1 (left_mem_Icc.mpr P.time.1.le)⟩
  rw [P.two_eq]
  apply eLpNorm_congr_ae
  rw [Sharp.slab_open] at he ⊢
  exact u.time_weak.eq_of_source d.weak_entries he

end Curvature.Optical.Massive.EnergySpace.Smooth
