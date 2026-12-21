import Curvature.Weighted.WeakCalculus.Classical
import Curvature.Sobolev.Three
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Sobolev bound from a weighted value

Part 5, Lemma 27.44 (`st:fm029-4:weighted-value`). The weighted
alternative for the homogeneous inequality uses no unweighted L²
hypothesis on the field itself.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Einstein.EndWaves.Transfer

open Weighted (X weight)
open Sobolev (S₃ classicalGradient)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : X → E}

theorem classical_weak (hf : ContDiff ℝ 1 f) :
    Sobolev.HasWeakGradient ⊤ f (classicalGradient f) := by
  letI := FiniteDimensional.complete ℝ E
  exact ⟨hf.continuous.locallyIntegrable.locallyIntegrableOn _,fun _ =>
    Sobolev.hasWeakDeriv_of_contDiffOn hf.contDiffOn _⟩

theorem weighted_value (hf : ContDiff ℝ 1 f) (hw : MemLp (weight⁻¹ • f) 2)
    (hd : MemLp (classicalGradient f) 2) :
    MemLp f 6 ∧ lpNorm f 6 volume ≤ S₃ * lpNorm (classicalGradient f) 2 volume := by
  obtain ⟨hm,h⟩ := Sobolev.sobolev_three (classical_weak hf) hd (.inr hw)
  refine ⟨hm,?_⟩
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd.2.ne) h
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal Sobolev.S₃_pos.le,
    toReal_eLpNorm hm.1,toReal_eLpNorm hd.1] at hb

end Curvature.Einstein.EndWaves.Transfer
