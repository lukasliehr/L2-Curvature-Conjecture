import Curvature.Initial.ForcedStrip.Measurable.Tests
import Curvature.Initial.ForcedStrip.Norms.Tests
import Curvature.Initial.Horizontal.FourierDerivative
import Curvature.Sharp.Fractional.Block
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Multiplication on planar distribution classes

For `st:fd062-2:multipliers`, the common domain of ordinary
multiplication is the L² part of the given Sobolev space. In
particular, compact smooth tests are always in that domain.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.PlanarMultipliers
open Parabolic.Graph (Plane)
open Sobolev (Hs L2Class axis classicalGradient Gradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Measurable (testMap dense)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


abbrev Field := Plane → ℂ
abbrev Core := Test 2 ℂ
abbrev L2 := L2Class 2 ℂ

variable {b K : ℝ} {m f : Field} {u : Horizontal b}

theorem core_mem (φ : Core) : MemLp (⇑φ) 2 volume :=
  φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport

theorem core_rep (b : ℝ) (φ : Core) : Represents (⇑φ) (testMap b φ) := by
  refine ⟨(core_mem φ).locallyIntegrable (by norm_num),Subtype.ext (funext fun ψ => ?_)⟩
  rw [complexInjection_apply,L1Loc.injection_ofFunction]
  exact Hs.action_ofSchwartz b (schwartz φ) (schwartz ψ)

theorem physical (hb : 0 ≤ b) (hu : Represents f u) :
    ⇑(Hs.physical hb u) =ᵐ[volume] f :=
  ForcedStrip.Norms.physical (hu.lower hb)

theorem represents (hb : 0 ≤ b) (he : ⇑(Hs.physical hb u) =ᵐ[volume] f) :
    Represents f u := by
  have hm := (Lp.memLp (Hs.physical hb u)).ae_eq he
  refine ⟨hm.locallyIntegrable (by norm_num),Subtype.ext (funext fun φ => ?_)⟩
  rw [complexInjection_apply,Hs.action_physical hb,L1Loc.injection_ofFunction]
  exact integral_congr_ae (he.mono fun y hy => congrArg (φ y * ·) hy)

/-- A continuous multiplier that agrees on every ordinary L²
representative, including at a negative Sobolev order. -/
structure Action (m : Field) (b K : ℝ) where
  op : Horizontal b →L[ℂ] Horizontal b
  bound : ‖op‖ ≤ K
  l2 : ∀ {f : Field} {u : Horizontal b}, MemLp f 2 volume → Represents f u →
    Represents (m * f) (op u)

namespace Action
variable (A : Action m b K)

theorem test (φ : Core) :
    Represents (fun y => m y * φ y) (A.op (testMap b φ)) :=
  A.l2 (core_mem φ) (core_rep b φ)

theorem unique (T : Horizontal b →L[ℂ] Horizontal b)
    (ht : ∀ φ : Core, Represents (fun y => m y * φ y) (T (testMap b φ))) : T = A.op :=
  DFunLike.coe_injective ((dense b).equalizer T.continuous A.op.continuous
    (funext fun φ => (ht φ).unique (A.test φ)))

theorem estimate (u : Horizontal b) : ‖A.op u‖ ≤ K * ‖u‖ :=
  A.op.le_of_opNorm_le A.bound u

include A in
theorem enlarge {K' : ℝ} (h : K ≤ K') : Nonempty (Action m b K') :=
  ⟨A.op,A.bound.trans h,A.l2⟩

theorem positive (hb : 0 ≤ b) (hu : Represents f u) : Represents (m * f) (A.op u) :=
  A.l2 ((Lp.memLp (Hs.physical hb u)).ae_eq (physical hb hu)) hu

end Action

end Curvature.Initial.PlanarMultipliers
