import Curvature.Registration.Strip.Bounds
import Curvature.Registration.UnitAtoms

/-!
# Full reference bounds for a registered family

For field (iii) of `st:fm188-1:family`, the logarithmic derivative is
bounded pointwise on the actual leaf through the point. The lapse
lower bound costs two. In the mixed budget, dropping the weak norm
preserves the time exponents and the original frame entries.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.UnitSlab

open Harmonic (X)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
variable {terminal : Bool} (R : UnitSlab terminal)

def logLength (p : R.M) : ℝ :=
  (R.slab.level ⟨R.τ p,R.slab.values p⟩).logLength ⟨p,rfl⟩

theorem logLength_leaf (s : R.J) (x : R.Slice s) :
    R.logLength x.val = (R.slab.level s).logLength x := by
  obtain ⟨s,hs⟩ := s
  obtain ⟨x,hx⟩ := x
  change R.τ x = s at hx
  subst s
  rfl

theorem logLength_acceleration (p : R.M) :
    R.logLength p = Real.sqrt (R.g p (R.C.acceleration p) (R.C.acceleration p)) := by
  let s : R.J := ⟨R.τ p,R.slab.values p⟩
  let x : R.Slice s := ⟨p,rfl⟩
  have he : R.C.acceleration p = _ := R.cartan.acceleration s x
  rw [he]
  exact Boost.logLength_eq (R.slab.level s).spatial R.τ x

def mixedPair :=
  R.arrayMixed R.A₀ 2 (.lp ⊤) + R.arrayMixed (R.dt R.A₀) 2 (.lp (42/13))

namespace SignedBounds

variable {R} {M η : ℝ} {ph : Fin 2 → UnitPhase R} (h : R.SignedBounds ph M η)

include h

theorem fullA_six (s : R.J) : R.arraySize R.C.A s 6 ≤ ENNReal.ofReal (M * η) := by
  refine le_trans ?_ ((le_iSup R.sliceBudget s).trans h.slice)
  unfold sliceBudget
  iterate 12 apply le_add_right
  exact le_add_left (le_add_left le_rfl)

theorem log_pointwise (p : R.M) : ENNReal.ofReal (R.logLength p) ≤ 2 * ENNReal.ofReal (M * η) :=
  (R.log_lapse_le h.lapse ⟨R.τ p,R.slab.values p⟩ ⟨p,rfl⟩).trans
    (mul_le_mul_right h.lapseGradient_le _)

theorem log_essential : eLpNorm R.logLength ⊤ R.dV ≤ 2 * ENNReal.ofReal (M * η) := by
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  refine .of_forall fun p => ?_
  rw [Real.enorm_of_nonneg (show 0 ≤ R.logLength p from Real.sqrt_nonneg _)]
  exact h.log_pointwise p

theorem mixedPair_le : R.mixedPair ≤ ENNReal.ofReal (M * η) := le_self_add.trans h.mixed

end SignedBounds
end Curvature.Registration.UnitSlab
