import Curvature.Einstein.State.Path
import Curvature.Wave.Centered.AllOrders

/-!
# The wave system for one frozen iterate

For `st:fd029-3:linear-step` the zeroth order matrix vanishes.
The forcing includes the time coefficient, so inversion on its
admissible range recovers the normalized right side exactly.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

open Reduction (E State decode)
open Wave (Point centeredSlab)
open Wave.Centered (dtCentered)

def system (G : Field E) : Wave.System 3 40 :=
  ⟨fun p => Reduction.A₀ (G p.1 p.2),fun j p => Reduction.A (G p.1 p.2) j,0⟩

def force (G : Field E) (V : Field State) : Field State := fun t x =>
  Reduction.A₀ (G t x) (Reduction.B (G t x) (V t x) (V t x))

variable {T t : ℝ} {K L : Region} {G : Field E} {V Y : Field State}

theorem force_eq {x : Domain} (hz : G t x ∈ Reduction.domain) :
    force G V t x = Reduction.timeRow (-Reduction.source (G t x) (V t x)) :=
  Reduction.A₀_B hz _

theorem frozen_iff {x : Domain} (hz : G t x ∈ Reduction.domain) (D : State) :
    (system G).A₀ (t,x) D + (∑ j, (system G).A j (t,x) (spatial Y j t x)) +
        (system G).B (t,x) (Y t x) = force G V t x ↔ D = rhs G V Y t x := by
  change Reduction.A₀ (G t x) D +
    (∑ j, Reduction.A (G t x) j (spatial Y j t x)) + 0 = _ ↔ _
  rw [add_zero,← (Reduction.invertible hz).injective.eq_iff (a := D) (b := rhs G V Y t x),
    rhs,map_sub,map_sum]
  simp only [Reduction.A₀_P hz,← eq_sub_iff_add_eq,force]

theorem rhs_spatial {x : Domain} (hz : G t x ∈ Reduction.domain) (i : Fin 3) :
    Reduction.row i.succ (rhs G V Y t x) = Reduction.row 0 (spatial Y i t x) := by
  rw [rhs,map_sub,map_sum,Reduction.B_space hz]
  simp only [Reduction.P_space hz,Finset.sum_ite_eq,Finset.mem_univ,if_true,zero_sub,neg_neg]

theorem centered_slice {U : Point 3 → State} (hU : ContDiffOn ℝ ∞ U (centeredSlab T))
    (ht : t ∈ Icc (-T) T) : ContDiff ℝ ∞ (fun x => U (t,x)) :=
  contDiffOn_univ.mp (hU.comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ _ => ⟨ht,trivial⟩))

theorem centered_dx {U : Point 3 → State} (hU : ContDiffOn ℝ ∞ U (centeredSlab T))
    (ht : t ∈ Icc (-T) T) (x : Domain) (i : Fin 3) :
    Wave.dx U i (t,x) = spatial (Function.curry U) i t x :=
  ((((centered_slice hU ht).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt
    (Sobolev.axis i)) : HasDerivAt (fun s : ℝ => U (t,x + s • Sobolev.axis i)) _ 0).deriv

theorem centered_dt {U : Point 3 → State} (hU : ContDiffOn ℝ ∞ U (centeredSlab T))
    (ht : t ∈ Icc (-T) T) (x : Domain) :
    HasDerivWithinAt (fun s => U (s,x)) (dtCentered T U (t,x)) (Icc (-T) T) t := by
  have hc : ContDiffOn ℝ ∞ (fun s => U (s,x)) (Icc (-T) T) :=
    hU.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hs => ⟨hs,trivial⟩)
  exact (hc.differentiableOn (by simp) t ht).hasDerivWithinAt

theorem system_iff {U : Point 3 → State} (hU : ContDiffOn ℝ ∞ U (centeredSlab T))
    (ht : t ∈ Icc (-T) T) {x : Domain} (hz : G t x ∈ Reduction.domain) :
    (system G).A₀ (t,x) (dtCentered T U (t,x)) +
      (∑ j, (system G).A j (t,x) (Wave.dx U j (t,x))) +
        (system G).B (t,x) (U (t,x)) = force G V t x ↔
      dtCentered T U (t,x) = rhs G V (Function.curry U) t x := by
  simp_rw [centered_dx hU ht x]
  exact frozen_iff hz _

end Curvature.Einstein.Iteration
