import Curvature.Wave.LowUniqueness.Energy
import Curvature.Wave.LowUniqueness.Physical

/-!
# Uniqueness of Euclidean solutions in C(H¹) ∩ C¹(L²)

For `st:a3-linear-wave:euclidean`, subtract the two physical equations
before applying the homogeneous estimate. The comparison may be made
with any solution in the larger class, including the case in which the
first solution is originally given by its equations at Sobolev orders.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Wave.System.Bounded

open LowUniqueness

variable {d q : ℕ} {S : System d q} {T lam Λ : ℝ} (h : S.Bounded T lam Λ)
    {u v : ℝ → H d q 1} {u' v' F : ℝ → L d q}

theorem low_zero (hu : ContinuousOn u (Icc 0 T)) (hu' : ContinuousOn u' (Icc 0 T))
    (hdu : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun r => value (u r)) (u' t) (Icc 0 T) t)
    (heu : ∀ t ∈ Icc 0 T, multiply (h.timeCoeff 1 t) (u' t) +
      (∑ j, multiply (h.spaceCoeff j 1 t) (weakD j (u t))) +
        multiply (h.lowerCoeff 1 t) (value (u t)) = 0)
    (h₀ : value (u 0) = 0) : ∀ t ∈ Icc 0 T, u t = 0 := by
  refine homogeneous (a := h.timeCoeff 1) (b := fun j => h.spaceCoeff j 1)
    (c := h.lowerCoeff 1) (b' := h.dxCoeff) (Λ := Λ) h.time h.positive (h.M_nonneg 1)
    h.dtCoeff_continuous (fun _ ht => h.timeCoeff_derivative 1 ht) ?_ ?_
    (fun _ ht => h.spaceCoeff_derivative 1 ht) ?_ (fun _ ht => h.dtCoeff_bound le_rfl ht)
    (fun _ ht => h.dxCoeff_bound le_rfl ht) (fun _ ht => h.lowerCoeff_bound 1 ht)
    hu hu' hdu heu h₀
  · intro t ht x
    rw [h.timeCoeff_apply _ ht]
    exact h.A₀_sym _ ht
  · intro t ht j x
    rw [h.spaceCoeff_apply _ _ ht]
    exact h.A_sym _ _ ht
  · intro t ht x w
    rw [h.timeCoeff_apply _ ht]
    exact h.coercive _ ht w

theorem low_unique
    (hu : ContinuousOn u (Icc 0 T)) (hu' : ContinuousOn u' (Icc 0 T))
    (hdu : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun r => value (u r)) (u' t) (Icc 0 T) t)
    (heu : ∀ t ∈ Icc 0 T, multiply (h.timeCoeff 1 t) (u' t) +
      (∑ j, multiply (h.spaceCoeff j 1 t) (weakD j (u t))) +
        multiply (h.lowerCoeff 1 t) (value (u t)) = F t)
    (hv : ContinuousOn v (Icc 0 T)) (hv' : ContinuousOn v' (Icc 0 T))
    (hdv : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun r => value (v r)) (v' t) (Icc 0 T) t)
    (hev : ∀ t ∈ Icc 0 T, multiply (h.timeCoeff 1 t) (v' t) +
      (∑ j, multiply (h.spaceCoeff j 1 t) (weakD j (v t))) +
        multiply (h.lowerCoeff 1 t) (value (v t)) = F t)
    (h₀ : value (u 0) = value (v 0)) : EqOn u v (Icc 0 T) := by
  have hd (t) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun r => value (u r - v r)) (u' t - v' t) (Icc 0 T) t := by
    simp only [map_sub]
    exact (hdu t ht).sub (hdv t ht)
  have he (t) (ht : t ∈ Icc 0 T) :
      multiply (h.timeCoeff 1 t) (u' t - v' t) +
        (∑ j, multiply (h.spaceCoeff j 1 t) (weakD j (u t - v t))) +
        multiply (h.lowerCoeff 1 t) (value (u t - v t)) = 0 := by
    simp only [map_sub,Finset.sum_sub_distrib]
    rw [sub_add_sub_comm,sub_add_sub_comm,heu t ht,hev t ht,sub_self]
  have hw := h.low_zero (hu.sub hv) (hu'.sub hv') hd he (by rw [Pi.sub_apply,map_sub,h₀,sub_self])
  exact fun _ ht => sub_eq_zero.mp (hw _ ht)

theorem low_unique_of_solves
    {U : ℝ → H d q ↑(1:ℕ)} {V G : ℝ → H d q ↑(0:ℕ)}
    (hU : ContinuousOn U (Icc 0 T)) (hV : ContinuousOn V (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt
      (fun r => lower (by simp : (↑(0:ℕ):ℝ) ≤ ↑(1:ℕ)) (U r)) (V t) (Icc 0 T) t)
    (he : ∀ t ∈ Icc 0 T, h.solves none 0 t (U t) (V t) (G t))
    (hv : ContinuousOn v (Icc 0 T)) (hv' : ContinuousOn v' (Icc 0 T))
    (hdv : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun r => value (v r)) (v' t) (Icc 0 T) t)
    (hev : ∀ t ∈ Icc 0 T, multiply (h.timeCoeff 1 t) (v' t) +
      (∑ j, multiply (h.spaceCoeff j 1 t) (weakD j (v t))) +
        multiply (h.lowerCoeff 1 t) (value (v t)) = physical 0 (G t))
    (h₀ : physical 1 (U 0) = value (v 0)) :
    EqOn (fun t => asH1 (U t)) v (Icc 0 T) :=
  h.low_unique (F := fun t => physical 0 (G t)) (asH1.continuous.comp_continuousOn hU)
    ((physical 0).continuous.comp_continuousOn hV)
    (fun t ht => derivative_asH1 (u := U) (hd t ht))
    (fun t ht => h.low_equation ht (he t ht)) hv hv' hdv hev ((value_asH1 _).trans h₀)

end Curvature.Wave.System.Bounded
