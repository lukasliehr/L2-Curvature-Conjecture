import Curvature.Wave.EnergyCoefficients

/-!
# Realizing the order-zero equation in physical L²

For `st:a3-linear-wave:euclidean`, the weak spatial derivative of
the real H¹ realization is the order-zero Sobolev derivative.
Multiplication by every zeroth coefficient has the same physical
action at all orders.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Wave

variable {d q : ℕ}

namespace LowUniqueness

/-- Identify the real-order H¹ used by the slice energy and the
natural-order one used by the scale of solutions. -/
def asH1 {d q : ℕ} : H d q ↑(1:ℕ) →L[ℝ] H d q 1 :=
  lower (by simp)

theorem value_asH1 (u : H d q ↑(1:ℕ)) : value (asH1 u) = physical 1 u :=
  physical_lower _ _ _

theorem weakD_asH1 (j : Fin d) (u : H d q ↑(1:ℕ)) :
    weakD j (asH1 u) = physical 0 (spatialPartial 0 j u) := by
  have he := weakD_spec j (asH1 u)
  rw [value_asH1] at he
  apply Lp.ext
  simpa only [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using
    he.unique (spatialPartial_weak 0 j u)

theorem derivative_asH1 {I : Set ℝ} {t : ℝ} {u : ℝ → H d q ↑(1:ℕ)} {v : H d q ↑(0:ℕ)}
    (hd : HasDerivWithinAt (fun r => lower (by simp : (↑(0:ℕ):ℝ) ≤ ↑(1:ℕ)) (u r)) v I t) :
    HasDerivWithinAt (fun r => value (asH1 (u r))) (physical 0 v) I t := by
  have hh := (physical 0).hasFDerivAt.comp_hasDerivWithinAt t hd
  simpa only [value_asH1,Function.comp_def,physical,physical_lower] using hh

end LowUniqueness

namespace System.Bounded
open Multipliers (mulH_physical)
open LowUniqueness

variable {S : System d q} {T lam Λ t : ℝ} (h : S.Bounded T lam Λ)

set_option maxHeartbeats 650000 in
theorem low_equation {U : H d q ↑(1:ℕ)} {V F : H d q ↑(0:ℕ)}
    (ht : t ∈ Icc 0 T) (he : h.solves none 0 t U V F) :
    multiply (h.timeCoeff 1 t) (physical 0 V) +
      (∑ j, multiply (h.spaceCoeff j 1 t) (weakD j (asH1 U))) +
      multiply (h.lowerCoeff 1 t) (value (asH1 U)) = physical 0 F := by
  have h₀ : h.timeCoeff 1 t = h.timeCoeff 0 t := by
    ext x
    rw [h.timeCoeff_apply _ ht,h.timeCoeff_apply _ ht]
  have h₁ (j : Fin d) : h.spaceCoeff j 1 t = h.spaceCoeff j 0 t := by
    ext x
    rw [h.spaceCoeff_apply _ _ ht,h.spaceCoeff_apply _ _ ht]
  have h₂ : h.lowerCoeff 1 t = h.lowerCoeff 0 t := by
    ext x
    rw [h.lowerCoeff_apply _ ht,h.lowerCoeff_apply _ ht]
  have hl : physical 0 (lower (by simp : (↑(0:ℕ):ℝ) ≤ ↑(1:ℕ)) U) = physical 1 U :=
    physical_lower _ _ _
  have hx := (h.unprojected _ _ _ _ _).mp he
  rw [h.principal_apply] at hx
  rw [← hx,add_assoc]
  simp only [h₀,h₂,value_asH1,map_add,map_sum]
  simp only [weakD_asH1,h₁,mulH_physical,hl]

end System.Bounded
end Curvature.Wave
