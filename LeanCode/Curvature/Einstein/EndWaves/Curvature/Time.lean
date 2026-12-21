import Curvature.Einstein.EndWaves.Curvature.Spatial

/-!
# Spacetime partials from the solved state equation

For `st:fe001-1:waves`, induct on the number of time slots, keeping
the full available order p. The equation for the innermost time slot
only involves one spatial derivative and a quadratic term. Every
coefficient is evaluated on the same compact matrix region.
-/

open Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator ContDiff Topology

noncomputable section

namespace Curvature.Einstein.EndWaves.Ambient
open Iteration (openSlab isOpen_openSlab inSpacetime metricField)
open Sobolev (axis)
open Reduction (State)

variable {p k r : ℕ} {M : ℝ} {w : Sample p M → ℝ}

theorem metric_jet (h : Jet w k r 1 state) : Jet w (k+1) r 0 metricArray := by
  have sm : Smooth (metricArray (p := p) (M := M)) := fun s => s.solution.solves.smooth
  have hm : Bound w 0 metricArray := Bound.coefficient (A := metricArray) (φ := id) w
    (Filled.K_compact (by norm_num : (1:ℝ) ≤ 4)) (fun s => s.solution.values) continuousOn_id
  refine Jet.of_step sm hm fun i t ht => ?_
  have hi := ((h.restrict le_rfl (show t ≤ r by omega)).map (Reduction.row i)).map
    Reduction.decode.toContinuousLinearMap
  exact hi.congr fun s z hz => congrFun (s.solution.state z hz) i

private theorem coeff {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : Reduction.E → V} (h : Jet w k r 0 metricArray)
    (hφ : ContDiffOn ℝ ∞ φ Reduction.domain) :
    Jet w k r 0 (fun s z => φ (entryEquiv 4 (metricArray s z))) := by
  let L := Filled.region (show (1:ℝ) ≤ 4 by norm_num)
  refine (h.map (entryEquiv 4).toContinuousLinearMap).coefficient
    (Reduction.region_compact L) ?_ Reduction.domain_open (Reduction.region_subset L) hφ
  intro s z hz
  change Reduction.decode (entryEquiv 4 (metricArray s z)) ∈ L.carrier
  rw [Reduction.decode,ContinuousLinearEquiv.symm_apply_apply]
  exact s.solution.values hz

theorem time_jet (h : Jet w (k+1) r 1 state) : Jet w k r 2 (δ 0 state) := by
  have gm := (metric_jet h).restrict (show k ≤ k+1+1 by omega) le_rfl
  have hu := h.restrict (Nat.le_succ k) le_rfl
  have hq := ((coeff gm Reduction.B_smooth).apply hu).apply hu
  have hp (i : Fin 3) := (coeff gm (Reduction.P_smooth i)).apply
    (h.step i.succ (t := r) (by simp))
  refine (hq.sub (Jet.sum Finset.univ hp)).congr fun s z hz => ?_
  have hs := StateEquation.of_jet (by norm_num : (1:ℝ) ≤ 4) (isOpen_openSlab s.T)
    s.solution.solves.smooth s.solution.values (U := state s) s.solution.state hz
    (s.solution.reduced _ hz)
  refine hs.2.1.trans ?_
  dsimp only
  rw [StateEquation.P_apply, add_comm, sub_eq_add_neg]
  rfl

theorem state_jet (p : ℕ) (M : ℝ) (hp : 2 ≤ p) (r : ℕ) :
    Jet (majorant (p := p) (M := M)) p r 1 state := by
  induction r with
  | zero => exact spatial_state
  | succ r ih =>
    refine ⟨state_smooth,fun L hL hT => ?_⟩
    by_cases h : 0 ∈ L
    · have hperm := List.perm_cons_erase h
      have hl := hperm.length_eq
      have ht := hperm.count_eq 0
      simp only [List.length_cons] at hl
      simp only [List.count_cons_self] at ht
      have hU := time_jet (ih.restrict (show p-1+1 ≤ p by omega) le_rfl)
      have hd := hU.est (L.erase 0) (by omega) (by omega)
      rw [show 1 + L.length = 2 + (L.erase 0).length by omega]
      exact hd.congr fun s => derivs_perm state_smooth hperm.symm s
    · exact ih.est L hL (by simp [List.count_eq_zero_of_not_mem h])

end Curvature.Einstein.EndWaves.Ambient
