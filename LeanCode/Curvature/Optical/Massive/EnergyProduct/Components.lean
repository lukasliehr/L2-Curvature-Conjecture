import Curvature.Optical.Massive.EnergyProduct.Bulk

/-!
# Multiplication of component energies

Multiply the continuous half-order representative of the first factor
by the spatial Sobolev representative of the second factor. The product
represents the prescribed pointwise list on almost all spatial slices.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.EnergyProduct

open Sharp (X Cutoff slab time)
open Sharp.Euclidean (energy)
open EnergySpace (Components Spatial traceCost)
open Sobolev (L2Class Hs)
open Heat.Parameter (Time completed)
open Hodge (intervalMeasure)
open Fourier.ProductL2 (slice slice_of_ae)

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {s : ℝ} (C : Cutoff) (b : V →L[ℝ] W →L[ℝ] E)
    {f : Base → V} {g : Base → W} {U : ℝ → First W}

theorem traceCost_pos : 0 < traceCost := by
  have hh := Sharp.PlaneSobolev.C_pos Sharp.PlaneSobolev.half_range
  unfold traceCost
  positivity

def flatCost (m n : ℕ) := (1 + Arrays.bulkCost (1/4)) * factor m n * traceCost

theorem flatCost_pos (m n : ℕ) : 0 < flatCost m n := by
  have hh := traceCost_pos
  have hb := Arrays.one_le_bulkCost (by norm_num : (0:ℝ) < 1/4)
  have hc := one_le_factor m n
  unfold flatCost
  positivity

theorem value_norm (u : Half V) (w : First W) :
    ‖product C b u w‖ₑ ≤
      ENNReal.ofReal (factor (finrank ℝ V) (finrank ℝ W)) * ‖b‖ₑ * ‖u‖ₑ * ‖w‖ₑ := by
  have hp := one_le_factor (finrank ℝ V) (finrank ℝ W)
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_mul (zero_le_one.trans hp),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (value_bound C b _ _)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem measurable (hf : AEStronglyMeasurable f (slab s)) (hg : AEStronglyMeasurable g (slab s)) :
    AEStronglyMeasurable (fun z => b (f z) (g z)) (slab s) :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    ((b.continuous.comp_aestronglyMeasurable hf).prodMk hg)

private theorem operation {A B D : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
    (M : A →L[ℝ] B →L[ℝ] D) {u : ℝ → A} {w : ℝ → B}
    (hu : AEStronglyMeasurable u (time s)) (hw : AEStronglyMeasurable w (time s)) :
    AEStronglyMeasurable (fun t => M (u t) (w t)) (time s) :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    ((M.continuous.comp_aestronglyMeasurable hu).prodMk hw)

set_option maxHeartbeats 850000 in
theorem components (hs : 0 < s) (d : EnergySpace.Components s f)
    (hg : AEStronglyMeasurable g (slab s)) (hU : EnergySpace.Spatial s g U) :
    let v := fun z => b (f z) (g z)
    MemLp v 2 (slab s) ∧
    eLpNorm v 2 (slab s) + Xq C .two (restrict s v) ≤
      ENNReal.ofReal (flatCost (finrank ℝ V) (finrank ℝ W)) * ‖b‖ₑ *
        energy s f * eLpNorm U 2 (time s) := by
  intro v
  obtain ⟨A,hA,_,hA'⟩ := d.half_trace hs C
  let z := fun t => product C b (A t) (U t)
  have hm : AEStronglyMeasurable z (time s) := by
    have hm' : AEStronglyMeasurable A (time s) :=
      hA.aestronglyMeasurable measurableSet_Icc
    exact operation (product C b) hm' hU.mem.1
  have he : ∀ᵐ t ∂time s, ⇑(Hs.realPhysical h₄ (z t)) =ᵐ[volume] fun x => v (t,x) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,d.value.ae,hU.ae] with t ht ht' hx
    refine (value_ae C b (A t) (U t)).trans ?_
    rw [(hA' t ht).1]
    filter_upwards [ht',hx] with x h₁ h₂
    exact congrArg₂ (fun u w => b u w) h₁ h₂
  have hb : eLpNorm z 2 (time s) ≤
      ENNReal.ofReal (factor (finrank ℝ V) (finrank ℝ W)) * ‖b‖ₑ *
      (ENNReal.ofReal traceCost * energy s f) * eLpNorm U 2 (time s) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ hU.mem.1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (value_norm C b (A t) (U t)).trans
      (mul_le_mul_left (mul_le_mul_right (le_self_add.trans (hA' t ht).2) _) _)
  have hi := (Sharp.Euclidean.energy_finite_iff f).mpr ((EnergySpace.components_iff hs).mpr ⟨d⟩)
  have hz : MemLp z 2 (time s) :=
    ⟨hm,hb.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi)) hU.mem.2)⟩
  obtain ⟨hv,hh,hh'⟩ := spatial_bulk C (by norm_num : (0:ℝ) < 1/4)
    (measurable b d.mem.1 hg) hz he
  refine ⟨hv,(add_le_add hh hh').trans ?_⟩
  rw [← one_add_mul]
  refine (mul_le_mul_right hb _).trans_eq ?_
  have h₁ := Arrays.one_le_bulkCost (by norm_num : (0:ℝ) < 1/4)
  have h₂ := one_le_factor (finrank ℝ V) (finrank ℝ W)
  rw [flatCost,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one]
  ac_rfl

end Curvature.Optical.Massive.EnergyProduct
