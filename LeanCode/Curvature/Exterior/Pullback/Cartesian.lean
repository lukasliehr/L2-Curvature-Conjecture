import Curvature.Exterior.Pullback.Jets

/-!
# Cartesian norms after the pullback

For `st:fd094-1:pullback`, take the supremum of each multi-index
before summing. The rescaled second form is the physical second form
times the same fixed length in every spatial partial.
-/

open Filter Metric Set
open scoped ENNReal Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Pullback

open Einstein (SpatialVector Mat)
open Trajectory (slice outer)
open Optical.JetProducts (jet)
open Initial.Annulus (cNorm)
open Weighted (JetIndex)

variable {p : Parameters} {η τ M H t G L F : ℝ} {f : Fields} {j m : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} {d : Comparison p η f j c τ M C} {Y : Trajectory.Field}

def count (m : ℕ) (D : ℝ) := 1 + (Fintype.card (JetIndex m):ℝ) * |D|

theorem count_one (m : ℕ) (D : ℝ) : 1 ≤ count m D :=
  le_add_of_nonneg_right (by positivity)

theorem collect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : SpatialVector → E} {D b : ℝ} (hb : 0 ≤ b)
    (hu : ContDiffOn ℝ ∞ u Trajectory.inner) (he : ∀ x ∈ Trajectory.inner, jet m u x ≤ D*b) :
    cNorm Trajectory.inner m u ≤ ENNReal.ofReal (count m D * b) := by
  refine (Trajectory.cNorm_of_jet isOpen_ball hu he).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (le_abs_self D) (Nat.cast_nonneg _)).trans
      (le_add_of_nonneg_left zero_le_one)) hb

def formsCost (m : ℕ) (G L F : ℝ) :=
  count m (metricCost m G L F) + count m (secondCost m G L F)

theorem formsCost_one (m : ℕ) (G L F : ℝ) : 1 ≤ formsCost m G L F :=
  (count_one _ _).trans (le_add_of_nonneg_right (zero_le_one.trans (count_one ..)))

theorem scale_cNorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : SpatialVector → E} {a : ℝ} (ha : 0 ≤ a) (hu : ContDiff ℝ ∞ u) (m : ℕ) :
    cNorm Trajectory.inner m (fun x => a • u x) = ENNReal.ofReal a * cNorm Trajectory.inner m u := by
  let L : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  have he (α : Weighted.Index) (x : SpatialVector) :
      Extension.Classical.classicalPartial α (fun y => a • u y) x =
        a • Extension.Classical.classicalPartial α u x :=
    GraphJets.Model.post L hu.contDiffAt (Sobolev.coordinateDirections α)
  simp only [cNorm,he,enorm_smul,Real.enorm_of_nonneg ha,Finset.mul_sum,ENNReal.mul_iSup]

theorem scale_second (d : Comparison p η f j c τ M C) (ht : t ∈ Icc 0 (width f j)) (m : ℕ) :
    cNorm Trajectory.inner m ((f.scaled (radius j) c).k t) =
      ENNReal.ofReal (lengthScale (radius j)) * cNorm Trajectory.inner m
        (fun y => f.k (lengthScale (radius j)*t) (c + lengthScale (radius j) • y)) := by
  let a := lengthScale (radius j)
  have he : a*t ∈ Icc 0 f.S := by
    have hh := Rescale.maps_domain f.S (radius_pos j) c
      (Einstein.BottomConstraints.mem_domain.mpr ⟨ht,mem_univ (0:SpatialVector)⟩)
    rw [placement_point,Einstein.BottomConstraints.mem_domain] at hh
    exact hh.1
  have hk := contDiffOn_univ.mp (d.input.patch he).smooth_second
  rw [funext (d.input.scaled_second (radius_pos j) c ht)]
  exact scale_cNorm (scale_pos (radius_pos j)).le
    (hk.comp (f := fun z : SpatialVector => c + a • z) (by fun_prop)) m

variable (h : Buffered d H Y) (hG : 0 ≤ G) (hL : 0 ≤ L)
include h hG hL

theorem scalar (hw : Motion d Y m G L) (ht : t ∈ Icc 0 (width f j)) :
    cNorm Trajectory.inner m ((f.scaled (radius j) c).lapse t - 1) ≤
      ENNReal.ofReal (count m (lapseCost m G L) * (η^2 / radius j)) :=
  collect (d.scales h).1.1 ((d.scaled_lapse_smooth h ht).sub contDiffOn_const)
    fun _ hy => lapse_jet h hG hL hw ht hy

theorem forms (hw : Motion d Y (m+1) G L) (hf : Forms d Y m F)
    (ht : t ∈ Icc 0 (width f j)) :
    cNorm Trajectory.inner m ((f.scaled (radius j) c).spatial t - 1) +
      cNorm Trajectory.inner m ((f.scaled (radius j) c).k t) ≤
      ENNReal.ofReal (formsCost m G L F * f.enlarged η j) := by
  have hb := (d.scales h).2.1
  have h₁ := collect hb ((d.scaled_metric_smooth h ht).sub contDiffOn_const)
    fun _ hy => metric_jet h hG hL hw hf ht hy
  have h₂ := collect hb (d.scaled_second_smooth h ht)
    fun _ hy => second_jet h hG hL hw hf ht hy
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [formsCost,add_mul,ENNReal.ofReal_add
    (mul_nonneg (zero_le_one.trans (count_one ..)) hb)
    (mul_nonneg (zero_le_one.trans (count_one ..)) hb)]

end Curvature.Exterior.Pullback
