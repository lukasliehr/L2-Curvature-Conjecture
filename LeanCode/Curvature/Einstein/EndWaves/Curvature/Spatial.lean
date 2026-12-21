import Curvature.Einstein.EndWaves.Curvature.Rules
import Curvature.Einstein.EndWaves.Products

/-!
# Spatial derivatives of the first-order wave state

For `st:fe001-1:waves`, identify each ordered list without a time
direction with a spatial multi-index derivative on the same slice.
The estimates use the spatial tuple through order p, together with a
uniform pointwise bound through order p-2.
-/

open Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator ContDiff Topology

noncomputable section

namespace Curvature.Einstein.EndWaves.Ambient
open Iteration (openSlab isOpen_openSlab inSpacetime metricField)
open Sobolev (axis directional)
open Reduction (State)

variable {p n m k r : ℕ} {M : ℝ}

def state (s : Sample p M) := inSpacetime s.U
def metricArray (s : Sample p M) := metricField s.G
def majorant (s : Sample p M) := ‖Z p (s.U (s.z 0)) (spacePart s.z)‖

theorem state_smooth : Smooth (state (p := p) (M := M)) := by
  intro s
  refine (StateEquation.state_smooth (isOpen_openSlab _) s.solution.solves.smooth).congr ?_
  intro x hx
  exact Reduction.toJet.injective ((s.solution.state x hx).symm.trans
    (StateEquation.state_jet (metricField s.G) x).symm)

theorem slice_properties (s : Sample p M) :
    ContDiff ℝ ∞ (s.U (s.z 0)) ∧ Weighted.MemSobolev ⊤ p (s.U (s.z 0)) := by
  obtain ⟨a,ha,ha'⟩ := exists_between (abs_lt.mpr s.mem)
  have hc := s.solution.smooth a ⟨lt_of_le_of_lt (abs_nonneg _) ha,ha'⟩
  have ht := Ioo_subset_Icc_self (abs_lt.mp ha)
  exact ⟨hc.smooth ht,hc.memSobolev _ ht⟩

private theorem directional_smooth (s : Sample p M) (L : List X) :
    ContDiffOn ℝ ∞ (directional L (state s)) (openSlab s.T) := by
  induction L with
  | nil => exact state_smooth s
  | cons v L ih => exact (ih.fderiv_of_isOpen (isOpen_openSlab _)
      (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

private theorem spatial_directional (s : Sample p M) (L : List (Fin 3)) :
    EqOn (directional ((L.map Fin.succ).map axis) (state s))
      (inSpacetime (fun t => directional (L.map axis) (s.U t))) (openSlab s.T) := by
  induction L with
  | nil => exact fun _ _ => rfl
  | cons i L ih =>
    intro z hz
    have hu := (isOpen_openSlab _).mem_nhds hz
    have hd := ((directional_smooth s ((L.map Fin.succ).map axis)).congr ih.symm
      |>.contDiffAt hu).differentiableAt (by simp)
    simp only [List.map_cons,directional]
    rw [(ih.eventuallyEq_of_mem hu).fderiv_eq]
    exact Iteration.inSpacetime_space hd i

private theorem only_space (L : List (Fin 4)) (h : L.count 0 = 0) :
    ∃ J : List (Fin 3), L = J.map Fin.succ := by
  induction L with
  | nil => exact ⟨[],rfl⟩
  | cons i L ih =>
    cases i using Fin.cases with
    | zero => simp at h
    | succ i =>
      obtain ⟨J,rfl⟩ := ih (by simpa [List.count_cons] using h)
      exact ⟨i::J,rfl⟩

private theorem spatial_derivs (s : Sample p M) (L : List (Fin 3)) :
    directional ((L.map Fin.succ).map axis) (state s) s.z =
      Mixed.derivs axis (Sobolev.multiplicity L) (s.U (s.z 0)) (spacePart s.z) := by
  rw [spatial_directional s L s.mem, Mixed.derivs_axis]
  exact Sobolev.directional_perm isOpen_univ
    (((slice_properties s).1.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffOn)
    le_rfl (Sobolev.coordinateDirections_perm L) (mem_univ _)

theorem spatial_state : Jet (majorant (p := p) (M := M)) p 0 1 state := by
  refine ⟨state_smooth,fun L hL hT => ?_⟩
  obtain ⟨J,hJ⟩ := only_space L.reverse (by simpa using hT)
  have hj : Weighted.degree (Sobolev.multiplicity J) = L.length := by
    have he := (Sobolev.coordinateDirections_perm J).length_eq
    have ht := congrArg List.length hJ
    simp only [List.length_reverse,List.length_map] at ht
    simpa [Weighted.degree,ht] using he.symm
  let C := max 1 (Weighted.euclideanConstant.toReal * M)
  have hc : 1 ≤ C := le_max_left _ _
  refine ⟨C,zero_le_one.trans hc,fun s => ?_⟩
  rw [derivs_eq,hJ,spatial_derivs]
  obtain ⟨hs,hm⟩ := slice_properties s
  constructor
  · intro hn
    exact (factor_sup hs hm s.size (by rw [hj]; omega) _).trans (le_max_right _ _)
  · intro _ _
    exact (le_Z (hj.le.trans hL) _ _).trans (le_mul_of_one_le_left (norm_nonneg _) hc)

end Curvature.Einstein.EndWaves.Ambient
