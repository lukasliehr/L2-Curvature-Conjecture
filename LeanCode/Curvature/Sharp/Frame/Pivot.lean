import Curvature.Sharp.Frame.Basic
import Curvature.Sharp.Frame.Density.Leaf

/-!
# Changing the measure in frame coordinates

The component list of a tensor represents its geometric class
in the real Hilbert space for the metric area measure. The
identity of representatives gives the two bounded maps to and
from the Lebesgue pivot.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis)
open Heat.Plane (Comparable)

namespace Pivot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ ν : Measure X} {c : ℝ} (h : ν ≪ μ)
    (hc : 0 ≤ c) (hb : ∀ f : X → E, eLpNorm f 2 ν ≤ ENNReal.ofReal c * eLpNorm f 2 μ)

omit [NormedSpace ℝ E] in
theorem finite (hb : ∀ f : X → E, eLpNorm f 2 ν ≤ ENNReal.ofReal c * eLpNorm f 2 μ)
    (u : Lp E 2 μ) : MemLp u 2 ν :=
  ⟨(Lp.stronglyMeasurable u).aestronglyMeasurable,(hb u).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp u).2)⟩

def transfer (h : ν ≪ μ) (hc : 0 ≤ c)
    (hb : ∀ f : X → E, eLpNorm f 2 ν ≤ ENNReal.ofReal c * eLpNorm f 2 μ) :
    Lp E 2 μ →L[ℝ] Lp E 2 ν := by
  let L : Lp E 2 μ →ₗ[ℝ] Lp E 2 ν := {
    toFun u := (finite hb u).toLp u
    map_add' u v := by
      apply Lp.ext
      refine (finite hb (u+v)).coeFn_toLp.trans (EventuallyEq.trans (h.ae_le (Lp.coeFn_add u v)) ?_)
      exact ((finite hb u).coeFn_toLp.add (finite hb v).coeFn_toLp).symm.trans
        (Lp.coeFn_add _ _).symm
    map_smul' t u := by
      apply Lp.ext
      refine (finite hb (t • u)).coeFn_toLp.trans (EventuallyEq.trans (h.ae_le (Lp.coeFn_smul t u)) ?_)
      exact ((finite hb u).coeFn_toLp.const_smul t).symm.trans (Lp.coeFn_smul _ _).symm }
  refine L.mkContinuous c ?_
  intro u
  change ‖(finite hb u).toLp u‖ ≤ _
  rw [Lp.norm_toLp,Lp.norm_def]
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (Lp.eLpNorm_ne_top u)) (hb u)
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at he

theorem transfer_ae (u : Lp E 2 μ) : ⇑(transfer h hc hb u) =ᵐ[ν] u := (finite hb u).coeFn_toLp

theorem transfer_bound (u : Lp E 2 μ) : ‖transfer h hc hb u‖ ≤ c * ‖u‖ := by
  change ‖(finite hb u).toLp u‖ ≤ _
  rw [Lp.norm_toLp,Lp.norm_def]
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (Lp.eLpNorm_ne_top u)) (hb u)
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at he

end Pivot

namespace Leaf

variable {K : ℝ} {M : ℝ≥0∞} (L : Leaf K M)

variable (r : ℕ)

def read : L.Pivot r ≃L[ℝ] L2Class 2 (ListSpace r) := by
  let f : L.Pivot r →L[ℝ] L2Class 2 (ListSpace r) :=
    Pivot.transfer L.P.volume_ac (Real.sqrt_nonneg K) (fun u => (leaf_two L.P u).2)
  let g : L2Class 2 (ListSpace r) →L[ℝ] L.Pivot r :=
    Pivot.transfer (withDensity_absolutelyContinuous _ _) (Real.sqrt_nonneg K)
      (fun u => (leaf_two L.P u).1)
  have he (u) : ⇑(f u) =ᵐ[volume] u := Pivot.transfer_ae _ _ _ _
  have hd (v) : ⇑(g v) =ᵐ[L.P.μ] v := Pivot.transfer_ae _ _ _ _
  exact {
    toLinearMap := f.toLinearMap
    invFun := g
    left_inv u := Lp.ext ((hd (f u)).trans (L.P.ae_iff.mpr (he u)))
    right_inv v := Lp.ext ((he (g v)).trans (L.P.ae_iff.mp (hd v)))
    continuous_toFun := f.continuous
    continuous_invFun := g.continuous }

theorem read_ae (u : L.Pivot r) : ⇑(L.read r u) =ᵐ[volume] u :=
  Pivot.transfer_ae L.P.volume_ac (Real.sqrt_nonneg K) (fun f => (leaf_two L.P f).2) u

theorem unread_ae (v : L2Class 2 (ListSpace r)) : ⇑((L.read r).symm v) =ᵐ[L.P.μ] v :=
  Pivot.transfer_ae (withDensity_absolutelyContinuous _ _) (Real.sqrt_nonneg K)
    (fun f => (leaf_two L.P f).1) v

theorem read_bound (u : L.Pivot r) : ‖L.read r u‖ ≤ √K * ‖u‖ :=
  Pivot.transfer_bound L.P.volume_ac (Real.sqrt_nonneg K) (fun f => (leaf_two L.P f).2) u

theorem unread_bound (v : L2Class 2 (ListSpace r)) : ‖(L.read r).symm v‖ ≤ √K * ‖v‖ :=
  Pivot.transfer_bound (withDensity_absolutelyContinuous _ _) (Real.sqrt_nonneg K)
    (fun f => (leaf_two L.P f).1) v

end Leaf
end Curvature.Sharp.Frame
