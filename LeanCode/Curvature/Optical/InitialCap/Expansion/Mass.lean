import Curvature.Optical.InitialCap.Expansion.FieldNorms

/-!
# The mass aspect at the initial boundary

Step 3 of Lemma `st:fd096-3:expansion`. The mass aspect is the sum of a normal derivative of order
one half and of products of two functions of order one half. Each product has a summable dyadic
decomposition, which bounds the heat sum of the mass aspect on every section.
-/

open Filter MeasureTheory Metric Set Matrix Module
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (field)
open Sobolev (Hs axis)
open Sharp (X Cutoff)
open Sharp.Euclidean (realSize_physical)
open Sharp.ProductEnvelope (cost cost_pos)
open Sharp.Frame (ListSpace Word)
open Heat (Profiles)
open CutTrace (Weak Positive)
open Massive.Arrays (bulkCost)
open Bootstrap

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The Fourier norm of a function of order one half. -/
theorem positive_size {f : X → ℝ} {B : ℝ} (h : Positive (1/2) f B) :
    MemLp f 2 volume ∧ fourierSize (1/2) f ≤ ENNReal.ofReal B := by
  obtain ⟨h₀,u,hu,he⟩ := h
  have hm : MemLp f 2 volume := (Lp.memLp _).ae_eq he
  refine ⟨hm,?_⟩
  have hl : hm.toLp f = Hs.realPhysical h₀ u := Lp.ext (hm.coeFn_toLp.trans he.symm)
  rw [fourierSize,dif_pos hm,hl,realSize_physical,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hu

theorem bulkCost_half : 0 ≤ bulkCost (1/2) := mul_nonneg (by positivity)
  (inv_nonneg.mpr (sub_nonneg.mpr
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))))

/-- Square integrable functions whose dyadic blocks have a sum linear in the size. -/
def Blocked (C : Cutoff) {ι : Type*} (η : ι → ℝ) (f : ι → X → ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ i, MemLp (f i) 2 volume ∧ fourierBlocks C (f i) ≤ ENNReal.ofReal (A * η i)

namespace Blocked
variable {C : Cutoff} {ι : Type*} {η : ι → ℝ} {f g : ι → X → ℝ}

theorem congr (h : Blocked C η f) (he : ∀ i y, g i y = f i y) : Blocked C η g := by
  rwa [show g = f from funext fun i => funext fun y => he i y]

theorem of_half (h : Half η f) : Blocked C η f := by
  obtain ⟨B,hB,hb⟩ := h.bound (ContinuousLinearMap.id ℝ ℝ)
  refine ⟨bulkCost (1/2) * B,mul_nonneg bulkCost_half hB,fun i => ?_⟩
  have hp := positive_size (positive_of_weak (hb i))
  refine ⟨hp.1,(blocks_half C hp.1).trans ?_⟩
  rw [mul_assoc,ENNReal.ofReal_mul bulkCost_half]
  exact mul_le_mul_right hp.2 _

theorem add (hη : ∀ i, 0 ≤ η i) (hf : Blocked C η f) (hg : Blocked C η g) :
    Blocked C η fun i y => f i y + g i y := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  refine ⟨A+B,add_nonneg hA hB,fun i => ⟨(ha i).1.add (hb i).1,?_⟩⟩
  refine (blocks_add C (ha i).1 (hb i).1).trans ((add_le_add (ha i).2 (hb i).2).trans_eq ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg hA (hη i)) (mul_nonneg hB (hη i)),add_mul]

theorem scale (c : ℝ) (hf : Blocked C η f) : Blocked C η fun i y => c * f i y := by
  obtain ⟨A,hA,ha⟩ := hf
  let T : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ
  refine ⟨‖T‖*A,by positivity,fun i => ⟨(ha i).1.const_mul c,?_⟩⟩
  refine (blocks_map C (ha i).1 T).trans ?_
  rw [mul_assoc,ENNReal.ofReal_mul (norm_nonneg T)]
  exact mul_le_mul_right (ha i).2 _

theorem zero : Blocked C η fun (_ : ι) (_ : X) => (0:ℝ) :=
  (of_half (Half.zero (E := ℝ))).congr fun _ _ => rfl

theorem sum {κ : Type*} (s : Finset κ) (hη : ∀ i, 0 ≤ η i) {u : κ → ι → X → ℝ}
    (h : ∀ k ∈ s, Blocked C η (u k)) : Blocked C η fun i y => ∑ k ∈ s, u k i y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero.congr fun _ _ => Finset.sum_empty
  | insert a s ha ih =>
    refine ((h a (Finset.mem_insert_self a s)).add hη (ih fun k hk =>
      h k (Finset.mem_insert_of_mem hk))).congr fun i y => ?_
    rw [Finset.sum_insert ha]

/-- The product of two families of order one half. -/
theorem mul (hη : ∀ i, 0 ≤ η i) (hT : ∀ i, η i ≤ 1) (hf : Half η f) (hg : Half η g) :
    Blocked C η fun i y => f i y * g i y := by
  obtain ⟨A,hA,ha⟩ := hf.bound (ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨B,hB,hb⟩ := hg.bound (ContinuousLinearMap.id ℝ ℝ)
  have hc : 0 ≤ cost := cost_pos.le
  refine ⟨cost*A*B,by positivity,fun i => ?_⟩
  have h := blocks_mul C (positive_of_weak (ha i)) (positive_of_weak (hb i))
  refine ⟨h.1,h.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hp : 0 ≤ cost*A*B*η i := mul_nonneg (by positivity) (hη i)
  calc cost*(A*η i)*(B*η i) = cost*A*B*η i*η i := by ring
    _ ≤ cost*A*B*η i*1 := mul_le_mul_of_nonneg_left (hT i) hp
    _ = _ := mul_one _

end Blocked

/-- The squared length of the null form in entries. -/
theorem chiSq_entries (C : Slice) (w : Angular.Sphere) (x : Ambient) :
    C.chiSq w x = ∑ k : Fin 3, ∑ j : Fin 3,
      (C.phys w).raise x (C.chi w x) (axis k) j * (C.phys w).raise x (C.chi w x) (axis j) k := by
  rw [Slice.chiSq,Chart.traceL_eq_sum _ (RicciCoordinates.basis 3)]
  simp only [RicciCoordinates.basis_repr,RicciCoordinates.basis_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  generalize (C.phys w).raise x (C.chi w x) = T
  have h : (EuclideanSpace.proj k : Ambient →L[ℝ] ℝ) (T (T (axis k))) =
      ∑ j, (EuclideanSpace.proj k : Ambient →L[ℝ] ℝ) (T (T (axis k) j • axis j)) := by
    conv_lhs => rw [← Sobolev.sum_coord_axis (T (axis k)),map_sum,map_sum]
  refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul,map_smul,smul_eq_mul]
  rfl

namespace Family
variable {ι : Type*} (F : Family ι)

theorem size_one (i : ι) : F.η i ≤ 1 := (F.size_le i).trans (by norm_num)

theorem half_raise (j k : Fin 3) : Half F.η (fun i y => ((F.C i).phys (F.w i)).raise (F.Y i y)
    ((F.C i).chi (F.w i) (F.Y i y)) (axis k) j) :=
  (((Half.comp_op F.coef_R F.half_chi).const_apply (axis k)).clm
    (EuclideanSpace.proj j)).congr fun _ _ => rfl

variable {F} (A : F.Normal) (C : Cutoff)
include A

/-- The mass aspect has a summable dyadic decomposition. -/
theorem blocked_mass : Blocked C F.η (fun i y => (F.C i).M (F.w i) (F.Y i y)) := by
  have hη := F.nonneg
  have h₁ : Blocked C F.η (fun i y => (F.C i).chiSq (F.w i) (F.Y i y)) :=
    (Blocked.sum Finset.univ hη fun k _ => Blocked.sum Finset.univ hη fun j _ =>
      Blocked.mul hη F.size_one (F.half_raise j k) (F.half_raise k j)).congr
        fun i y => chiSq_entries _ _ _
  have h₂ := Blocked.mul (C := C) hη F.size_one (F.half_d.add F.half_nu) F.half_tau
  have h₃ : Blocked C F.η _ := Blocked.of_half (F.half_Ntau A)
  refine (((h₃.scale (-2)).add hη (h₁.scale (-1))).add hη (h₂.scale (-1))).congr fun i y => ?_
  rw [Slice.M]
  ring

theorem heat_mass (p : Profiles) : ∃ B : ℝ, 0 ≤ B ∧ ∀ i,
    heatBlocks p (F.leaf i) ((F.S i).scalar ((F.C i).M (F.w i))) ≤
      ENNReal.ofReal (B * F.η i) := by
  let C : Cutoff := Heat.Bands.Cutoff.standard
  obtain ⟨B,hB,hb⟩ := blocked_mass A C
  obtain ⟨K,hK,hk⟩ := (F.leaf_norms C p 0).2
  let T : ℝ →L[ℝ] ListSpace (0+0) := LinearMap.toContinuousLinearMap {
    toFun := fun a => WithLp.toLp 2 fun _ => a
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  refine ⟨K*(‖T‖*B),by positivity,fun i => (hk i _).trans ?_⟩
  have he : (F.leaf i).list ((F.S i).scalar ((F.C i).M (F.w i))) =
      fun y => T ((F.C i).M (F.w i) (F.Y i y)) := by
    funext y
    exact PiLp.ext fun w => F.list_scalar i _ y w
  rw [he,mul_assoc,ENNReal.ofReal_mul hK.le,mul_assoc,ENNReal.ofReal_mul (norm_nonneg T)]
  exact mul_le_mul_right ((blocks_map C (hb i).1 T).trans (mul_le_mul_right (hb i).2 _)) _

end Family
end Curvature.Optical.InitialCap
