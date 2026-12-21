import Curvature.Einstein.EndWaves.Curvature.Time

/-!
# Christoffel symbols and all-covariant curvature

For `st:fe001-1:waves`, form the same continuous multilinear maps as
in the chart curvature definition. The coefficient uses inversion of
a nondegenerate spacetime metric, with no positivity assumption on G.
-/

open Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator ContDiff Topology

noncomputable section

namespace Curvature.Einstein.EndWaves.Ambient
open Chart (Lin)

variable {p k r : ℕ} {M : ℝ} {w : Sample p M → ℝ}

def form (s : Sample p M) := metric (metricArray s)

private theorem smooth_form :
    ContDiffOn ℝ ∞ (fun A : Sym 4 => RicciCoordinates.form A.val) admissible := by
  unfold RicciCoordinates.form
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (symmetric_entry (g := id) contDiffOn_id i j).smul contDiffOn_const

theorem form_jet (h : Jet w k r 0 metricArray) : Jet w k r 0 form :=
  h.coefficient (Filled.K_compact (by norm_num : (1:ℝ) ≤ 4)) (fun s => s.solution.values)
    isOpen_admissible (Filled.region (by norm_num : (1:ℝ) ≤ 4)).subset smooth_form

theorem inverse_jet (h : Jet w k r 0 metricArray) :
    Jet w k r 0 (fun s z => (form s z).inverse) := by
  have hi : ContDiffOn ℝ ∞ (fun A : Sym 4 => (RicciCoordinates.form A.val).inverse)
      admissible := by
    refine isOpen_admissible.contDiffOn_iff.mpr fun A hA => ?_
    exact (RicciCoordinates.form_invertible (det_ne_zero (admissible_regular hA))).contDiffAt_map_inverse.comp A
      (smooth_form.contDiffAt (isOpen_admissible.mem_nhds hA))
  exact h.coefficient (Filled.K_compact (by norm_num : (1:ℝ) ≤ 4)) (fun s => s.solution.values)
    isOpen_admissible (Filled.region (by norm_num : (1:ℝ) ≤ 4)).subset hi

theorem connection_jet (h : Jet w (k+1) (r+1) 0 metricArray) :
    Jet w k r 1 (fun s => Chart.christoffel (form s)) := by
  let L := Chart.flipOp (E := X) (F := ℝ)
  let L' := Chart.flipOp (E := X) (F := Lin X ℝ)
  let R := ContinuousLinearMap.compL ℝ X (Chart.Form X) (Chart.Form X) L
  have hd := (form_jet h).derivative
  have hf := hd.map L'
  have hk := ((hd.add hf).sub (hf.map R)).map
    ((1/2:ℝ) • ContinuousLinearMap.id ℝ (Lin X (Chart.Form X)))
  have hi := (inverse_jet h).restrict (Nat.le_succ k) (Nat.le_succ r)
  exact (hi.map (ContinuousLinearMap.compL ℝ X (Lin X ℝ) X)).comp hk

theorem curvature_op_jet (h : Jet w (k+2) (r+2) 0 metricArray) :
    Jet w k r 2 (fun s => Chart.curvatureOp (Chart.christoffel (form s))) := by
  let L : Lin (Lin X (Lin X X)) (Lin (Lin X X) (Lin X (Lin X X))) :=
    (ContinuousLinearMap.compL ℝ X X X).precompR X |>.flip
  have hg := connection_jet h
  have hl := hg.restrict (Nat.le_succ k) (Nat.le_succ r)
  have hb := hg.derivative.add ((hl.map L).comp hl)
  exact hb.sub (hb.map (Chart.flipOp (E := X) (F := Lin X X)))

private def lowerMap : Lin (Chart.Form X) (Lin (Lin X X) (X [×2]→L[ℝ] ℝ)) :=
  LinearMap.toContinuousLinearMap {
    toFun := Chart.lowerEnd
    map_add' := by
      intro A B
      ext L v
      simp only [add_apply, Chart.lowerEnd_apply]
    map_smul' := by
      intro c A
      ext L v
      simp only [RingHom.id_apply, smul_apply,
        Chart.lowerEnd_apply] }

theorem lower_jet (h : Jet w k r 0 metricArray) :
    Jet w k r 0 (fun s z => Chart.lowerEnd (form s z)) :=
  (form_jet h).map lowerMap

theorem curvature_jet (h : Jet w (k+2) (r+2) 0 metricArray) :
    Jet w k r 2 (fun s => Chart.curvature (form s)) := by
  have hl := (lower_jet h).restrict (show k ≤ k+2 by omega) (show r ≤ r+2 by omega)
  have ht := hl.map (Chart.prependSlot (E := X) (F := Lin X X) 2)
  exact (ht.map (Chart.prependSlot (E := X) (F := Lin X (Lin X X)) 3)).apply
    (curvature_op_jet h)

theorem covariant_jet {q n : ℕ} {A : Family p M (X [×q]→L[ℝ] ℝ)}
    (h : Jet w (k+1) (r+1) 0 metricArray) (ha : Jet w (k+1) (r+1) n A) :
    Jet w k r (n+1) (fun s => Chart.covDeriv (Chart.christoffel (form s)) (A s)) := by
  have hl := ha.restrict (Nat.le_succ k) (Nat.le_succ r)
  have hc := (hl.map (Chart.slotAction (E := X) q).flip).comp (connection_jet h)
  exact (ha.derivative.sub hc).map (continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (q+1) => X) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem curvatureJet_jet (j : ℕ) (h : Jet w (k+2+j) (r+2+j) 0 metricArray) :
    Jet w k r (2+j) (fun s => Chart.curvatureJet (form s) j) := by
  induction j generalizing k r with
  | zero => exact curvature_jet h
  | succ j ih =>
    have h' := ih (k := k+1) (r := r+1) (h.restrict (by omega) (by omega))
    exact covariant_jet (h.restrict (by omega) (by omega)) h'

end Curvature.Einstein.EndWaves.Ambient
