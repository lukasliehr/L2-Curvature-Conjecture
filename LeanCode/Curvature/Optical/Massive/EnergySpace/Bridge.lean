import Curvature.Optical.Massive.EnergySpace.Bridge.Defect
import Curvature.Optical.Massive.EnergySpace.Bridge.Converse

/-!
# Equivalence with the weighted weak gradient

For `st:fm110-2:energy-space`, the identity on the common smooth
test core determines the lower-order term. The weighted tests are
therefore equivalent to the flat component equations even before
the corrected flat derivative is known to be square integrable.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Distributions Manifold Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab openSlab)
open Sharp.Frame (Leaf ListSpace Word)
open Sobolev (L2Class axis Gradient testD HasWeakDeriv)
open Bridge (Loc Test Tests dir mem_loc pairing tests)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {s : ℝ} {r : ℕ}

theorem Shift.local_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {M : ℝ} (A : Shift s M V) {v : Base → V}
    (hv : MemLp v 2 (slab s)) : Loc s (A.apply v) := by
  apply (locallyIntegrableOn_iff (openSlab s).isOpen.isLocallyClosed).mpr
  intro K hK hk
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (f := A.B)
    (A.continuous.mono (hK.trans Planar.open_subset))
  have hm := A.measurable hv.1
  rw [Sharp.slab_open] at hm hv
  have ha := Measure.restrict_mono_set (volume : Measure Base) hK
  have hi : MemLp (A.apply v) 2 (volume.restrict K) := by
    refine ⟨hm.mono_measure ha,(eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (g := v) (c := B) ?_ 2).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (hv.mono_measure ha).2)⟩
    exact (ae_restrict_mem hk.measurableSet).mono fun z hz => (A.B z).le_of_opNorm_le (hB z hz) _
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hk.measure_lt_top⟩
  exact hi.integrable (by norm_num)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {C₀ h η : ℝ} (D : Leaves C₀ h η s E M) (hc : h + η ≤ (2*C₀)⁻¹)
    {v : Base → ListSpace r} {w : Base → Gradient 2 (ListSpace r)}


theorem residual (Z : Test s r) :
    (fun z => D.J z • ⟪Z z,frame (D.family hc) w z⟫_ℝ -
      D.J z • ⟪D.slabAdjoint Z z,v z⟫_ℝ) =ᵐ[slab s]
      pairing (tests D Z) v (w + (shift (D.family hc) r).apply v) := by
  filter_upwards [Bridge.ae_open s] with z hz
  rw [Bridge.difference D hc Z v w hz,Bridge.defect_zero D hc Z _ hz,sub_zero]

theorem principal_mem (Z : Test s r) (hw : MemLp w 2 (slab s)) :
    Integrable (fun z => D.J z • ⟪Z z,frame (D.family hc) w z⟫_ℝ) (slab s) := by
  have hh : Integrable (fun z => ∑ i, ⟪tests D Z i z,w z i⟫_ℝ) (slab s) :=
    integrable_finsetSum _ fun i _ => Bridge.pair_mem _ (mem_loc (hw.eval_piLp i))
  exact hh.congr ((Bridge.ae_open s).mono fun z hz => (Bridge.principal D Z hz (w z)).symm)

theorem weighted_iff (hv : MemLp v 2 (slab s)) (hw : MemLp w 2 (slab s)) :
    D.WeakGradient v (frame (D.family hc) w) ↔ (shift (D.family hc) r).Weak v w := by
  constructor
  · intro hh
    have hg : Loc s (w + (shift (D.family hc) r).apply v) := (mem_loc hw).add ((shift (D.family hc) r).local_apply hv)
    refine Bridge.of_pairing (w := w + (shift (D.family hc) r).apply v) (mem_loc hv) (fun i =>
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 => ListSpace r) i).locallyIntegrableOn_comp hg) ?_
    intro T
    obtain ⟨Z,rfl⟩ := Bridge.surjective D T
    obtain ⟨hi,hj,he⟩ := hh Z
    rw [← integral_congr_ae (residual D hc Z (v := v) (w := w)),integral_sub hi hj,he,sub_self]
  intro hh Z
  have hi := principal_mem D hc Z hw
  have he := residual D hc Z (v := v) (w := w)
  have hp := Bridge.pairing_mem (tests D Z) (v := v) (w := w + (shift (D.family hc) r).apply v)
    (mem_loc hv) (fun i => (hh i).target)
  have hj : Integrable (fun z => D.J z • ⟪D.slabAdjoint Z z,v z⟫_ℝ) (slab s) := by
    refine (hi.sub hp).congr (he.mono fun z hz => ?_)
    rw [Pi.sub_apply,← hz,sub_sub_cancel]
  refine ⟨hi,hj,sub_eq_zero.mp ?_⟩
  rw [← integral_sub hi hj,integral_congr_ae he]
  exact Bridge.pairing_zero (tests D Z) hh

end Curvature.Optical.Massive.EnergySpace
