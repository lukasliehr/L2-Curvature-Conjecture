import Curvature.Graph.TensorJets.Derivative

/-!
# Curvature and the newest-first slot convention

The coordinate identity uses the actual Levi-Civita connection and
the project curvature tensor. In each covariant derivative the slot
action is on the full rank, including previous derivative slots.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Graph.TensorJets
open Chart (Lin Form)
open Sobolev (axis)

theorem connection : Formula 1 Chart.christoffel := by
  let L := Chart.flipOp (E := X) (F := ℝ)
  let R := ContinuousLinearMap.compL ℝ X (Form X) (Form X) L
  have hd := Formula.metric.derivative
  have hf := hd.map (Chart.flipOp (E := X) (F := Lin X ℝ))
  have hk := ((hd.add hf).sub (hf.map R)).map
    ((1/2:ℝ) • ContinuousLinearMap.id ℝ (Lin X (Form X)))
  exact (Formula.inv.map (ContinuousLinearMap.compL ℝ X (Lin X ℝ) X)).comp hk

theorem curvature_op :
    Formula 2 (fun g => Chart.curvatureOp (Chart.christoffel g)) := by
  let L : Lin (Lin X (Lin X X)) (Lin (Lin X X) (Lin X (Lin X X))) :=
    (ContinuousLinearMap.compL ℝ X X X).precompR X |>.flip
  have hb := connection.derivative.add ((connection.map L).comp connection)
  exact hb.sub (hb.map (Chart.flipOp (E := X) (F := Lin X X)))

private def lowerMap : Lin (Form X) (Lin (Lin X X) (X [×2]→L[ℝ] ℝ)) :=
  LinearMap.toContinuousLinearMap {
    toFun := Chart.lowerEnd
    map_add' := by
      intro A B
      ext L v
      simp only [add_apply, Chart.lowerEnd_apply]
    map_smul' := by
      intro c A
      ext L v
      simp only [RingHom.id_apply, smul_apply,Chart.lowerEnd_apply] }

theorem curvature : Formula 2 Chart.curvature := by
  have ht := (Formula.metric.map lowerMap).map (Chart.prependSlot (E := X) (F := Lin X X) 2)
  exact (ht.map (Chart.prependSlot (E := X) (F := Lin X (Lin X X)) 3)).apply curvature_op

theorem covariant {q n : ℕ} {A : Family (X [×q]→L[ℝ] ℝ)} (ha : Formula n A) :
    Formula (n+1) (fun g => Chart.covDeriv (Chart.christoffel g) (A g)) := by
  have hc := (ha.map (Chart.slotAction (E := X) q).flip).comp connection
  exact (ha.derivative.sub hc).map (continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (q+1) => X) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem curvatureJet (j : ℕ) : Formula (2+j) (fun g => Chart.curvatureJet g j) := by
  induction j with
  | zero => exact curvature
  | succ j ih => exact covariant ih

theorem component (j : ℕ) (I : Fin (4+j) → Fin 4) :
    Formula (2+j) (fun g x => Chart.curvatureJet g j x (axis ∘ I)) :=
  (curvatureJet j).map (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (4+j) => X) ℝ (axis ∘ I))

end Curvature.Graph.TensorJets
