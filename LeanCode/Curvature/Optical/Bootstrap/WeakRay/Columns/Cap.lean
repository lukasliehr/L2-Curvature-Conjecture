import Curvature.Optical.Bootstrap.WeakRay.Columns.Coefficients

/-!
# The half-order cap estimate for the lowered coordinate vector

For `st:fd112-2:weak-ray` use the actual value at zero in the
smooth coframe. Each of its two classical derivatives satisfies
the same spatial bound at every time. The bilinear multiplier
acts on the full real list, including its new first slot.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.WeakRay

open Sharp (X Cutoff slab Q)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy)
open Sobolev (Gradient axis classicalGradient HasWeakGradient hasWeakDeriv_of_contDiffOn)
open Heat (Profiles)
open Planar (strip)
open SectionCurl.Commutator (D Z D_smooth D_space)
open Columns (coframe coframe_smooth width width_pos)

variable {C : Cutoff} {p : Profiles} {K₀ h η s t : ℝ} (A : SmallFace C p K₀ h η s)
    {r : ℕ} {F : PlaneEvent → ListSpace r} (a : Fin 2)

local notation "J" => Time.Domain.closedInterval A.duration

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

def columnField (F : PlaneEvent → ListSpace r) (a : Fin 2) (z : PlaneEvent) :
    Gradient 2 (ListSpace r) := tensor r (coframe A a z) (F z)

theorem columnField_apply (F : PlaneEvent → ListSpace r) (a : Fin 2) (z : PlaneEvent) (i : Fin 2) :
    columnField A F a z i = column A a i z • F z := rfl

theorem testField_eq (θ : X → ℝ) (F : PlaneEvent → ListSpace r) (a : Fin 2) :
    testField A θ F a = columnField A (fun z => θ z.2 • (θ z.2 • F z)) a := rfl

theorem columnField_smooth (hF : ContDiffOn ℝ ∞ F (strip s)) (a : Fin 2) :
    ContDiffOn ℝ ∞ (columnField A F a) (strip s) :=
  ((tensor r).contDiff.comp_contDiffOn (coframe_smooth A a)).clm_apply hF

namespace Columns

theorem coframe_slice (ht : t ∈ Icc 0 s) :
    let m := fun x => coframe A a (t,x)
    MemLp m ⊤ volume ∧ MemLp (classicalGradient m) 2 volume ∧
      HasWeakGradient ⊤ m (classicalGradient m) ∧
      Massive.Multiplier.size m (classicalGradient m) ≤ ENNReal.ofReal (3 * width K₀) := by
  intro m
  have hs : ContDiff ℝ ∞ m := CutTrace.smooth_slice (coframe_smooth A a) ht
  have hw : ContDiffOn ℝ 1 m (⊤ : TopologicalSpace.Opens X) :=
    (hs.of_le (by simp)).contDiffOn
  have hm : eLpNorm m ⊤ volume ≤ ENNReal.ofReal (width K₀) :=
    eLpNormEssSup_le_of_ae_bound (.of_forall fun x => coframe_le A (z := (t,x)) (ClosedData.mem ht) a)
  have hc (i) : AEStronglyMeasurable (fun x => classicalGradient m x i) volume :=
    ((hs.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis i))).aestronglyMeasurable
  have hg (i) : eLpNorm (fun x => classicalGradient m x i) 2 volume ≤
      ENNReal.ofReal (width K₀) := by
    have he (x : X) : classicalGradient m x i = D J (Z (axis i)) (coframe A a) (t,x) :=
      (D_space («J» := J) (coframe_smooth A a) (z := (t,x)) (ClosedData.mem ht) (axis i)).symm
    rw [funext he]
    exact (slice_mixed A.duration (D_smooth («J» := J) (Z (axis i))
      (coframe_smooth A a)).continuousOn ht 2).trans (derivative_mixed A a (.inr ⟨i,rfl⟩))
  have hg' := gradient_le (G := classicalGradient m) hc hg
  refine ⟨⟨hs.continuous.aestronglyMeasurable,hm.trans_lt ENNReal.ofReal_lt_top⟩,
    memLp_piLp_iff.mpr (fun i => ⟨hc i,(hg i).trans_lt ENNReal.ofReal_lt_top⟩),
    ⟨(hasWeakDeriv_of_contDiffOn hw (axis 0)).source,
      fun i => hasWeakDeriv_of_contDiffOn hw (axis i)⟩,(add_le_add hm hg').trans_eq ?_⟩
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),ENNReal.ofReal_ofNat]
  ring

def capCost (K₀ : ℝ) (r : ℕ) :=
  Massive.Arrays.cost (finrank ℝ (ListSpace 1)) (finrank ℝ (ListSpace r)) * (3 * width K₀)

theorem capCost_pos (K₀ : ℝ) (r : ℕ) : 0 < capCost K₀ r :=
  mul_pos (zero_lt_one.trans_le (Massive.Arrays.cost_bounds _ _).1)
    (mul_pos (by norm_num) (width_pos _))

theorem column_cap (hF : ContDiffOn ℝ ∞ F (strip s)) (he : energy s F < ⊤) :
    Massive.Arrays.Bound (1/2) (fun x => columnField A F a (0,x))
      (capCost K₀ r * (energy s F).toReal) := by
  obtain ⟨hm,hg,hw,hn⟩ := coframe_slice A a (left_mem_Icc.mpr A.duration.le)
  refine (Massive.Arrays.half_product C (tensor r) hm hg hw (cap hF he)).mono ?_
  have h₀ := width_pos K₀
  have h₁ := zero_le_one.trans (Massive.Arrays.cost_bounds (finrank ℝ (ListSpace 1))
    (finrank ℝ (ListSpace r))).1
  have hb := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hn
  rw [ENNReal.toReal_ofReal (by positivity)] at hb
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_of_le_one_right h₁ (tensor_le r)) hb ENNReal.toReal_nonneg h₁)
    ENNReal.toReal_nonneg

end Columns
end Curvature.Optical.Bootstrap.WeakRay
