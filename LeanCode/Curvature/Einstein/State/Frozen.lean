import Curvature.Einstein.State.Frozen.Coefficients

/-!
# The normalized equation for the centered wave solution

For `st:fd029-3:linear-step`, a.e. agreement of the smooth force
representatives gives equality at every spatial point, separately at
each included time. Apply the inverse time block and read out the
three spatial evolution equations.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

open Reduction (E State decode)
open Wave (Point centeredSlab)
open Wave.Centered (dtCentered AllOrders)

variable {T t : ℝ} {K L : Region} {G : Field E} {V Y : Field State}

theorem Solves.spatial_row (hs : Solves T G V Y) (ht : t ∈ Icc (-T) T)
    (x : Domain) (hz : G t x ∈ Reduction.domain) (i : Fin 3) :
    HasDerivWithinAt (fun s => Reduction.row i.succ (Y s x))
      (Reduction.row 0 (spatial Y i t x)) (Icc (-T) T) t := by
  rw [← rhs_spatial (V := V) hz]
  exact (Reduction.row i.succ).hasFDerivAt.comp_hasDerivWithinAt t (hs t ht x)

namespace SmoothPath

variable (h : SmoothPath K L T G V) {u₀ : Wave.Data 3 40} {f : Wave.Tower 3 40}

theorem force_pointwise (w : AllOrders h.shift_full u₀ f)
    (hf : ∀ t ∈ Icc (-T) T, force G V t =ᵐ[volume] Wave.physical 0 (f 0 t))
    (ht : t ∈ Icc (-T) T) (x : Domain) : w.force (t,x) = force G V t x := by
  have he := (w.source t ht).trans (hf t ht).symm
  exact congrFun ((Continuous.ae_eq_iff_eq volume (centered_slice w.source_smooth ht).continuous
    (h.force_bounded.smooth _ ht).continuous).mp he) x

theorem solve_pointwise (w : AllOrders h.shift_full u₀ f)
    (hf : ∀ t ∈ Icc (-T) T, force G V t =ᵐ[volume] Wave.physical 0 (f 0 t)) :
    Solves T G V (Function.curry w.solution) := by
  intro t ht x
  have H := w.pointwise t ht x
  rw [h.force_pointwise w hf ht x] at H
  have he := (system_iff w.joint ht (Reduction.mem_domain (h.values t ht x))).mp H
  rw [← he]
  exact centered_dt w.joint ht x

theorem solve_spatial (w : AllOrders h.shift_full u₀ f)
    (hf : ∀ t ∈ Icc (-T) T, force G V t =ᵐ[volume] Wave.physical 0 (f 0 t))
    (ht : t ∈ Icc (-T) T) (x : Domain) (i : Fin 3) :
    HasDerivWithinAt (fun s => Reduction.row i.succ (w.solution (s,x)))
      (Reduction.row 0 (Wave.dx w.solution i (t,x))) (Icc (-T) T) t := by
  rw [centered_dx w.joint ht x]
  exact (h.solve_pointwise w hf).spatial_row ht x (Reduction.mem_domain (h.values t ht x)) i

end SmoothPath
end Curvature.Einstein.Iteration
