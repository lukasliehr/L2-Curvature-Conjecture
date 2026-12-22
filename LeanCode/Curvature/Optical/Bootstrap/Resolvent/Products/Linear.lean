import Curvature.Optical.Bootstrap.Resolvent.Data
import Curvature.Optical.Bootstrap.Resolvent.Bulk.Maps

/-!
# Operations on parallel fields with the bulk Fourier norm

For `st:fd112-2:torsion` and `st:fd112-2:shear` use the actual joint
lists, including arbitrary Borel representatives. A finite mixed
norm already supplies bulk L² membership. The inequalities retain
the extended value and allow a zero map on an infinite input.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X Cutoff slab)
open Massive (Xq Xq_eq)
open Massive.EnergyProduct (restrict)
open Heat.Parameter (Time)
open Planar.Bands (restrict_measure)

variable {s : ℝ} {C : Cutoff} {V Y : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

theorem mixed_mem {f : PlaneEvent → V} (hf : mixed C s f < ⊤) : MemLp f 2 (slab s) := by
  have he : MeasurableEmbedding (fun z : Time s × X => (z.1.val,z.2)) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap MeasurableEmbedding.id
  rw [← (restrict_measure s).map_eq,he.memLp_map_measure_iff]
  exact (Blocks.bulk C hf).1

theorem mixed_congr (C : Cutoff) {f g : PlaneEvent → V} (he : f =ᵐ[slab s] g) :
    mixed C s f = mixed C s g := by
  have h {u v : PlaneEvent → V} (hu : u =ᵐ[slab s] v) : mixed C s v ≤ mixed C s u := by
    rcases eq_or_lt_of_le (le_top : mixed C s u ≤ ⊤) with htop|hf
    · rw [htop]; exact le_top
    exact (bulk_Xq_congr C (Blocks.bulk C hf).1 (restrict_ae_iff.mpr hu)).symm.le
  exact le_antisymm (h he.symm) (h he)

theorem mixed_zero (C : Cutoff) (s : ℝ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    mixed C s (0 : PlaneEvent → V) = 0 := by
  have hz : Massive.Admissible .two (restrict s (0 : PlaneEvent → V)) (fun _ => 0) :=
    ⟨aestronglyMeasurable_const,fun _ => .of_forall fun _ => Lp.coeFn_zero _ _ _,by simp⟩
  rw [mixed,Xq_eq C hz]
  simp [Massive.realX,Massive.Z,Massive.T_two]

theorem mixed_map (C : Cutoff) (s : ℝ) (D : V →L[ℝ] Y) (f : PlaneEvent → V) :
    mixed C s (D ∘ f) ≤ ENNReal.ofReal ‖D‖ * mixed C s f := by
  by_cases hd : D = 0
  · subst D
    change mixed C s (0 : PlaneEvent → Y) ≤ _
    rw [mixed_zero]
    exact zero_le
  by_cases hu : mixed C s f = ⊤
  · rw [hu,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hd)).ne']
    exact le_top
  have ha := Massive.Xq_admissible C hu
  have he := Xq_eq C (ha.map D)
  refine he.trans_le ?_
  rw [ofReal_norm,mixed,Xq_eq C ha]
  exact Massive.Arrays.realX_map C D _

theorem mixed_add (C : Cutoff) (s : ℝ) (f g : PlaneEvent → V) :
    mixed C s (f+g) ≤ mixed C s f + mixed C s g := by
  rcases eq_or_lt_of_le (le_top : mixed C s f ≤ ⊤) with ht|hf
  · rw [ht,top_add]; exact le_top
  rcases eq_or_lt_of_le (le_top : mixed C s g ≤ ⊤) with ht|hg
  · rw [ht,add_top]; exact le_top
  have hu := mixed_mem hf
  have hv := mixed_mem hg
  rw [mixed,mixed,mixed,← joint_toLp_Xq C (hu.add hv),← joint_toLp_Xq C hu,
    ← joint_toLp_Xq C hv,MemLp.toLp_add,map_add]
  exact bulk_Xq_add C _ _

theorem mixed_smul (C : Cutoff) (s : ℝ) (a : ℝ) (f : PlaneEvent → V) :
    mixed C s (a • f) ≤ ENNReal.ofReal |a| * mixed C s f := by
  refine (mixed_map C s (a • ContinuousLinearMap.id ℝ V) f).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le

theorem mixed_sub (C : Cutoff) (s : ℝ) (f g : PlaneEvent → V) :
    mixed C s (f-g) ≤ mixed C s f + mixed C s g := by
  have hh := mixed_smul C s (-1) g
  rw [neg_one_smul,abs_neg,abs_one,ENNReal.ofReal_one,one_mul] at hh
  rw [sub_eq_add_neg]
  exact (mixed_add C s f (-g)).trans (add_le_add le_rfl hh)

theorem mixed_sum (C : Cutoff) (s : ℝ) {ι : Type*} (I : Finset ι) (f : ι → PlaneEvent → V) :
    mixed C s (∑ i ∈ I, f i) ≤ ∑ i ∈ I, mixed C s (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,mixed_zero]
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (mixed_add _ _ _ _).trans (add_le_add le_rfl ih)

end Curvature.Optical.Bootstrap.Resolvent
