import Curvature.Optical.Massive.Slice.LocalData
import Curvature.Optical.Massive.Graph

/-!
# Recovering and estimating the differentiated shift

The first inversion gives membership with an uncontrolled constant.
Once the original section is bounded, a second application gives the
uniform estimate for that same solution. This applies locally and
globally and to either choice of sign.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Slice

open Sharp (X Cutoff)
open Sobolev (Hs Gradient HasWeakGradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open Initial.PlanarMultipliers
open Initial.ForcedStrip.Norms (Horizontal Represents testProduct testProduct_apply)
open Initial.ForcedStrip.Measurable (testMap)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

open Sobolev (L2Class)
open Sobolev.VectorDistribution (complexInjection_injective)
open Graph (Models Shifted)

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    {C₀ h η C : ℝ} {P : Small C₀ h η} {Q : Block V} (N : Models Q P C)
    (hq : Q.Clifford) {d : ℂ} (hd : d = Complex.I ∨ d = -Complex.I)

omit [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W] in
theorem top_bound {u : X → W} (hu : MemLp u ⊤ volume) :
    ∀ᵐ x ∂volume, ‖u x‖ ≤ lpNorm u ⊤ volume := by
  rw [← toReal_eLpNorm hu.1]
  filter_upwards [enorm_ae_le_eLpNormEssSup u volume] with x hx
  exact (toReal_enorm (u x)).symm.trans_le (ENNReal.toReal_mono hu.2.ne hx)

include N hq hd in
theorem recover (U : L1Loc 2 ℂ V) (hu : MemLp U.repr 2 volume)
    (f : Hs (-(1/2)) 2 V)
    (he : Q.weakExpr P.toPlane U + d • L1Loc.injection U = complexInjection (-(1/2)) f) :
    ∃ v : Hs (1/2) 2 V, ⇑(Hs.physical half.1.le v) =ᵐ[volume] U.repr ∧ ‖v‖ ≤ 2 * ‖f‖ := by
  have ht : Nonempty (Shifted Q P (-(1/2)) (1/2) d) := by
    rcases hd with rfl | rfl
    · exact ⟨N.halfPlus⟩
    exact ⟨N.halfMinus⟩
  obtain ⟨S⟩ := ht
  have h := N.unique hq S hd f U hu he
  refine ⟨S.e.symm f,?_,S.e.symm.toContinuousLinearMap.le_of_opNorm_le S.inverse _⟩
  rw [h]
  exact (Graph.physical_ae _ _).symm

def Equation (Q : Block V) (P : Small C₀ h η) (d : ℂ)
    (U : L1Loc 2 ℂ V) (r : Hs (-(1/2)) 2 V) (A : W →L[ℂ] V) (u : Hs 1 2 W) : Prop :=
  Q.weakExpr P.toPlane U + d • L1Loc.injection U =
    complexInjection (-(1/2)) r +
    Hessian.scalar (Hessian.gauss_smooth P.toPlane) (Hessian.matrix A (complexInjection 1 u))

include N hq hd in
theorem estimate (χ : Cutoff) {U : L1Loc 2 ℂ V} (hU : MemLp U.repr 2 volume)
    {r : Hs (-(1/2)) 2 V} {A : W →L[ℂ] V} {u : Hs 1 2 W}
    (he : Equation Q P d U r A u) (hu : MemLp (Hs.physical zero_le_one u) ⊤ volume) :
    ∃ v : Hs (1/2) 2 V, ⇑(Hs.physical half.1.le v) =ᵐ[volume] U.repr ∧
      ‖v‖ ≤ 2 * (‖r‖ + ‖A‖ * vectorCost C₀ W * η *
        (lpNorm (Hs.physical zero_le_one u) ⊤ volume + ‖u‖)) := by
  obtain ⟨z,hz,hz'⟩ := curvature P χ A u lpNorm_nonneg (top_bound hu)
  obtain ⟨v,hv,hn⟩ := recover N hq hd U hU (r + z) (by rw [map_add,hz']; exact he)
  exact ⟨v,hv,hn.trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add_right hz _)) (by norm_num))⟩

include N hq hd in
theorem improved (χ : Cutoff) {U : L1Loc 2 ℂ V} {r : Hs (-(1/2)) 2 V}
    {A : W →L[ℂ] V} {u : Hs 1 2 W} (he : Equation Q P d U r A u)
    (hu : MemLp (Hs.physical zero_le_one u) ⊤ volume)
    {v : Hs (1/2) 2 V} (hv : ⇑(Hs.physical half.1.le v) =ᵐ[volume] U.repr) :
    ‖v‖ ≤ 2 * (‖r‖ + ‖A‖ * vectorCost C₀ W * η *
      (lpNorm (Hs.physical zero_le_one u) ⊤ volume + ‖u‖)) := by
  obtain ⟨w,hw,hn⟩ := estimate N hq hd χ ((Lp.memLp _).ae_eq hv) he hu
  rwa [show w = v from Hs.physical_injective half.1.le (Lp.ext (hw.trans hv.symm))] at hn

end Curvature.Optical.Massive.Slice
