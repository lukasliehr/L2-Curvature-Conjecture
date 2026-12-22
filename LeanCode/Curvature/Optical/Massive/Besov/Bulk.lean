import Curvature.Optical.Massive.Besov.Inclusion
import Curvature.Optical.Massive.Continuous.Strong

/-!
# Bulk realization of slice operators

A strongly continuous and uniformly bounded family acts linearly
on time-dependent L² classes. Conjugation by the product isometry
gives the joint L² output, uniquely determined almost everywhere
in time by the stated action on spatial classes.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.Besov

open Sharp (X Cutoff project)
open Sobolev (L2Class)
open Heat.Parameter (Time completed)
open Hodge (intervalMeasure)
open Fourier.ProductL2 (slice toSlices toSlices_apply)

abbrev Bulk (s : ℝ) (E : Type*) [NormedAddCommGroup E] :=
  Lp E 2 ((intervalMeasure s).prod (volume : Measure X))

section Time
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {C s : ℝ}
    {A : Time s → E →L[ℂ] F} (hA : Strong A C)

local notation "Input" => Lp E 2 (intervalMeasure s)
local notation "Output" => Lp F 2 (intervalMeasure s)

include hA in
theorem time_mem (u : Input) : MemLp (fun t => A t (u t)) 2 (intervalMeasure s) :=
  (Lp.memLp u).of_le_mul (c := C) (hA.aestronglyMeasurable (Lp.aestronglyMeasurable u))
    (.of_forall fun t => hA.bound t _)

def timeLinear : Input →ₗ[ℂ] Output where
  toFun u := (time_mem hA u).toLp _
  map_add' u v := by
    apply Lp.ext
    refine (time_mem hA _).coeFn_toLp.trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    filter_upwards [Lp.coeFn_add u v,(time_mem hA u).coeFn_toLp,(time_mem hA v).coeFn_toLp]
      with t ha hu hv
    rw [ha,Pi.add_apply,Pi.add_apply,hu,hv,map_add]
  map_smul' c u := by
    apply Lp.ext
    refine (time_mem hA _).coeFn_toLp.trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
    filter_upwards [Lp.coeFn_smul c u,(time_mem hA u).coeFn_toLp] with t hs hu
    rw [hs,Pi.smul_apply,Pi.smul_apply,hu,map_smul,RingHom.id_apply]

theorem time_bound (u : Input) : ‖timeLinear hA u‖ ≤ C * ‖u‖ := by
  change ‖(time_mem hA u).toLp _‖ ≤ _
  rw [Lp.norm_toLp,Lp.norm_def]
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (Lp.eLpNorm_ne_top u)) (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (.of_forall fun t => hA.bound t (u t)) 2)
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hA.nonneg] at he

def timeOp : Input →L[ℂ] Output := (timeLinear hA).mkContinuous C (time_bound hA)

theorem time_ae (u : Input) : ⇑(timeOp hA u) =ᵐ[intervalMeasure s] fun t => A t (u t) :=
  (time_mem hA u).coeFn_toLp

end Time

section Joint
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [FiniteDimensional ℂ F] {C s : ℝ}
    {A : Time s → L2Class 2 E →L[ℂ] L2Class 2 F} (hA : Strong A C)

local instance sep : SeparableSpace (Lp ℝ 2 (volume : Measure X)) :=
  (Fourier.separable_euclidean_L2 2 ℝ).1

def sections (s : ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E] :
    Bulk s E ≃ₗᵢ[ℂ] Lp (L2Class 2 E) 2 (intervalMeasure s) :=
  Fourier.ProductL2.equiv ℂ _ _

theorem sections_ae (u : Bulk s E) : ⇑(sections s E u) =ᵐ[intervalMeasure s] slice volume u :=
  toSlices_apply u

def op : Bulk s E →L[ℂ] Bulk s F :=
  (sections s F).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((timeOp hA).comp (sections s E).toContinuousLinearEquiv.toContinuousLinearMap)

theorem sections_op (u : Bulk s E) :
    sections s F (op hA u) = timeOp hA (sections s E u) :=
  LinearIsometryEquiv.apply_symm_apply _ _

theorem op_bound (u : Bulk s E) : ‖op hA u‖ ≤ C * ‖u‖ := by
  rw [← (sections s F).norm_map,sections_op]
  exact (time_bound hA (sections s E u)).trans_eq (by rw [LinearIsometryEquiv.norm_map])

theorem op_ae (u : Bulk s E) : slice volume (op hA u) =ᵐ[intervalMeasure s]
    fun t => A t (slice volume u t) := by
  refine (sections_ae _).symm.trans ?_
  rw [sections_op]
  exact (time_ae hA _).trans (Strong.congr A (sections_ae u))

theorem op_iff (u : Bulk s E) (v : Bulk s F) :
    v = op hA u ↔ slice volume v =ᵐ[intervalMeasure s] fun t => A t (slice volume u t) := by
  constructor
  · rintro rfl
    exact op_ae hA u
  intro hv
  apply (sections s F).injective
  exact Lp.ext ((sections_ae v).trans (hv.trans ((op_ae hA u).symm.trans (sections_ae _).symm)))

theorem op_rep {f : Time s × X → E} (hf : MemLp f 2 ((intervalMeasure s).prod volume)) :
    Admissible .two (op hA (hf.toLp f)) (fun t => A t (slice volume f t)) := by
  have he := (mem_admissible (Lp.memLp (hf.toLp f))).congr_ae (mem_admissible hf) hf.coeFn_toLp
  have hv := mem_admissible (Lp.memLp (op hA (hf.toLp f)))
  refine ⟨hv.joint,fun _ => ?_,by simp⟩
  filter_upwards [hv.two rfl,op_ae hA (hf.toLp f),he] with t ht ht' ht''
  rw [ht',ht''] at ht
  exact ht

theorem measurable (χ : Cutoff) (u : Bulk s E) :
    StronglyMeasurable (slice volume u) ∧
    ∀ j, StronglyMeasurable (fun t => project χ j (slice volume u t)) := by
  have hu := Fourier.ProductL2.stronglyMeasurable_slice volume (Lp.stronglyMeasurable u)
  exact ⟨hu,fun j => (project χ j).continuous.comp_stronglyMeasurable hu⟩

end Joint
end Curvature.Optical.Massive.Besov
