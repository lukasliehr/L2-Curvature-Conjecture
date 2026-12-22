import Curvature.Sharp.EnergyEnvelope.Continuity

/-!
# The time trace and the full energy envelope

Lemma `sc:sharp:energy-envelope`. One constant, 35, works for every
positive duration. The continuous half-order representative agrees
with the original L² path pointwise on the closed interval, including
the initial datum in the definition of the energy.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Sharp.Energy
open Sobolev (L2Class Hs)
open Sequence (ellTwo)

variable {T t : ℝ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (u : Energy T F) (C : Cutoff)
attribute [local instance] complete sepE sep

open scoped Classical in
def halfPath (t : ℝ) : H (1/2) F :=
  if ht : t ∈ Icc 0 T then (u.half_member C ht).choose else 0

theorem halfPath_physical (ht : t ∈ Icc 0 T) :
    Hs.physical (by norm_num) (u.halfPath C t) = u.value t := by
  rw [halfPath,dif_pos ht]
  exact (u.half_member C ht).choose_spec.1

theorem halfPath_norm (ht : t ∈ Icc 0 T) : ‖u.halfPath C t‖ ≤ 35 * u.E := by
  rw [halfPath,dif_pos ht]
  exact (u.half_member C ht).choose_spec.2

theorem halfPath_initial : u.halfPath C 0 = u.initial :=
  Hs.physical_injective (by norm_num)
    ((u.halfPath_physical C (left_mem_Icc.mpr u.pos.le)).trans u.initial_eq.symm)

theorem halfPath_continuous : ContinuousOn (u.halfPath C) (Icc 0 T) :=
  u.continuous_half_of_physical C (fun _ => u.halfPath_physical C)

theorem halfPath_unique {v : ℝ → H (1/2) F}
    (hv : ∀ t ∈ Icc 0 T, Hs.physical (by norm_num) (v t) = u.value t) :
    EqOn (u.halfPath C) v (Icc 0 T) :=
  fun _ ht => Hs.physical_injective (by norm_num) ((u.halfPath_physical C ht).trans (hv _ ht).symm)

theorem energy_envelope :
    ellTwo (u.N C) ≤ 35 * ENNReal.ofReal u.E ∧
    (∑' j, ENNReal.ofReal (scale j) * eLpNorm (u.bandValue C j) ⊤ (time T) ^ 2) ^ (1/2:ℝ) ≤
      35 * (‖u.initial‖ₑ + eLpNorm u.dt 2 (slab T) ^ (1/2:ℝ) *
        eLpNorm u.space 2 (time T) ^ (1/2:ℝ)) ∧
    ContinuousOn (u.halfPath C) (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, Hs.physical (by norm_num) (u.halfPath C t) = u.value t) ∧
    (⨆ t ∈ Icc 0 T, ‖u.halfPath C t‖ₑ) ≤ 35 * ENNReal.ofReal u.E := by
  refine ⟨u.N_ellTwo C,?_,u.halfPath_continuous C,fun _ => u.halfPath_physical C,
    iSup₂_le fun t ht => ?_⟩
  · simpa only [ellTwo,u.traceSize_sq] using u.trace_ellTwo C
  · simpa only [ofReal_norm,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 35),
      ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (u.halfPath_norm C ht)

end Curvature.Sharp.Energy
