import Curvature.Initial.BranchEnergy.Trace
import Curvature.Initial.BranchEnergy.Heat

/-!
# The two divergence sources

The given source uses the trace from a pair of bulk bounds. For
the coefficient term the value, trace and derivative estimates
come from the corresponding fixed-time bounds on each row.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.BranchEnergy
open PlanarHeat (I measure l2 mem)
open Sobolev (Hs)
open ForcedStrip.Norms (Horizontal)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 480000

def squareSum {ι : Type*} [Fintype ι] (f : ι → ℝ) := √(∑ i, f i ^ 2)

theorem entry_le {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι) : f i ≤ squareSum f :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => f i ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _))

namespace Path
variable {r : ℝ} (f p : Path r) (F : Fin 2 → Path r)

def flux := squareSum (fun i => (F i).bulk 0) + squareSum (fun i => (F i).rate (-1))

theorem flux_nonneg : 0 ≤ flux F := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem resolve_bulk (i : Fin 2) : (f.resolve i).bulk 1 ≤ f.bulk 0 :=
  l2_le (f.low_cont 0) fun _ _ => B_le i _ _ (by norm_num) _

theorem resolve_rate (i : Fin 2) : (f.resolve i).rate 0 ≤ f.rate (-1) :=
  l2_le (f.low_jet (-1)) fun _ _ => B_le i _ _ (by norm_num) _

theorem resolve_Z (hr : -2 ≤ r) (hf : f.val (-2) = 0) (i : Fin 2) :
    (f.resolve i).Z ≤ 2 * (f.bulk 0 + f.rate (-1)) := by
  have he := (f.resolve i).trace hr (by simp [resolve,hf])
  have hd : (f.resolve i).rate (-1/2) ≤ (f.resolve i).rate 0 :=
    l2_le ((f.resolve i).low_jet 0) fun _ _ => down_le _ _ (by norm_num) _
  unfold Z
  linarith only [he,hd,f.resolve_rate i,f.resolve_bulk i]

theorem correction_flux (hr : -2 ≤ r) (hf : ∀ i, (F i).val (-2) = 0) :
    (correction F).Z ≤ 4 * flux F := by
  have he (i : Fin 2) : ((F i).resolve i).Z ≤ 2 * flux F :=
    ((F i).resolve_Z hr (hf i) i).trans (mul_le_mul_of_nonneg_left
      (add_le_add (entry_le (fun j => (F j).bulk 0) i)
        (entry_le (fun j => (F j).rate (-1)) i)) (by norm_num))
  exact (((F 0).resolve 0).Z_add ((F 1).resolve 1) hr).trans
    ((add_le_add (he 0) (he 1)).trans_eq (by ring))

structure Row (c : ℝ) : Prop where
  value : ∀ s ∈ I r, ‖(down 0) (f.val s)‖ ≤ c * ‖(down 1) (p.val s)‖
  trace : ∀ s ∈ I r, ‖negHalf (f.val s)‖ ≤ c * ‖(down (1/2)) (p.val s)‖
  rate : ∀ s ∈ I r, ‖(down (-3/2)) (f.dt s)‖ ≤
    c * (‖negHalf (p.dt s)‖ + ‖(down 1) (p.val s)‖)

variable {c : ℝ}

theorem resolve_row (hr : -2 ≤ r) (hc : 0 ≤ c) (h : Row f p c) (i : Fin 2) :
    (f.resolve i).Z ≤ 2 * c * p.Z := by
  have hv := (f.resolve_bulk i).trans
    (show f.bulk 0 ≤ c * p.bulk 1 from l2_mul (p.low_cont 1) hc h.value)
  have ht : (f.resolve i).top (1/2) ≤ c * p.top (1/2) := by
    refine sup_le hr fun s hs => ?_
    have he : ‖(down (1/2)) (B i (f.val s))‖ ≤ ‖negHalf (f.val s)‖ :=
      B_le i _ _ (by norm_num [base]) _
    exact he.trans ((h.trace s hs).trans (mul_le_mul_of_nonneg_left (p.le_top _ _ hs) hc))
  have hd : (f.resolve i).rate (-1/2) ≤ c * (p.rate (-1/2) + p.bulk 1) := by
    have he : (f.resolve i).rate (-1/2) ≤ f.rate (-3/2) :=
      l2_le (f.low_jet (-3/2)) fun _ _ => B_le i _ _ (by norm_num) _
    exact he.trans (l2_pair_mul (p.low_jet (-1/2)) (p.low_cont 1) hc h.rate)
  unfold Z
  linarith only [ht,hd,hv,mul_nonneg hc (p.top_nonneg hr (1/2)),mul_nonneg hc (p.rate_nonneg (-1/2))]

theorem correction_rows (hr : -2 ≤ r) (hc : 0 ≤ c) (h : ∀ i, Row (F i) p c) :
    (correction F).Z ≤ 4 * c * p.Z :=
  (((F 0).resolve 0).Z_add ((F 1).resolve 1) hr).trans
    ((add_le_add ((F 0).resolve_row p hr hc (h 0) 0)
      ((F 1).resolve_row p hr hc (h 1) 1)).trans_eq (by ring))

end Path
end Curvature.Initial.BranchEnergy
