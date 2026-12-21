import Curvature.Parabolic.Continuation.ForcingFive.Coefficient

/-!
# Differentiating only the slopes

For the weight-six terms in `st:strip:forcing-five`, the matrix
output ignores the four nuisance matrices. Set them to zero before
taking derivatives. Each slope letter lifts to a unit direction of
the finite-dimensional input space, without any ambient derivatives.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Continuation.ForcingFive

open Expansion (Letter)
open Graph (Plane Field size deviation)
open Graph.Coefficient (Allowed Source cost direction position Input Output Matrices P D G K
  V compactSet compactSet_subset coeff coeff_smooth open_V E)
open Sobolev (directional axis)

set_option synthInstance.maxSize 512

def frozen (g : Field) (w : Source) : Input :=
  let u := Graph.Coefficient.project 3 (g (position w))
  let m : Matrices := WithLp.toLp 1 (Sum.elim (fun _ => 0) ![u,0])
  WithLp.toLp 1 (m,direction w)

def inject (v : Source) : Input := WithLp.toLp 1 (0,direction v)

theorem inject_norm (i : Letter) : ‖inject i.dir‖ ≤ 1 := by
  rw [WithLp.prod_norm_eq_of_L1]
  change ‖(0 : Matrices)‖ + ‖direction i.dir‖ ≤ 1
  rw [norm_zero,zero_add]
  exact (allowed i).2

theorem frozen_shift (g : Field) (w : Source) {i : Letter} (hi : i.isP) (t : ℝ) :
    frozen g (w + t • i.dir) = frozen g w + t • inject i.dir := by
  have he : position i.dir = 0 := by
    cases i with
    | y => cases hi
    | z => cases hi
    | p i =>
      have hz : axis i.succ 0 = 0 := by simp [axis]
      change position (0,0,axis i.succ) = 0
      rw [Graph.Coefficient.position_apply,hz,add_zero]
      exact Graph.pointMap.map_zero
  unfold frozen
  rw [map_add,map_smul,he,smul_zero,add_zero,map_add,map_smul]
  apply WithLp.ofLp_injective 1
  refine Prod.ext ?_ rfl
  have hh (a : Matrices) : a = a + t • (0 : Matrices) :=
    (add_zero a).symm.trans (congrArg (a + ·) (show t • (0 : Matrices) = 0 from smul_zero (A := Matrices) t).symm)
  exact hh (frozen g w).fst

theorem coeff_diff (l : List Input) {z : Input} (hz : z ∈ V) :
    DifferentiableAt ℝ (directional l coeff) z := by
  have hc : ContDiffOn ℝ (1:ℕ) (directional l coeff) V :=
    Sobolev.directional_contDiffOn open_V
      (coeff_smooth.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl (1+l.length))) le_rfl
  exact (hc.contDiffAt (open_V.mem_nhds hz)).differentiableAt (by simp)

variable {R lo hi : ℝ} {g k : Field} (h : Data R lo hi g k)
include h

theorem frozen_metric (w : Source) : G (frozen g w) = g (position w) :=
  Graph.Coefficient.project_eq (h.toData.metric_symm _)

theorem frozen_mem (w : Source) : frozen g w ∈ V := by
  apply Graph.Coefficient.mem_of_positive
  rw [frozen_metric h]
  exact h.positive _

theorem frozen_compact (hg : deviation g ≤ 1/4) {w : Source}
    (hp : ‖direction w‖ ≤ 1) : frozen g w ∈ compactSet 1 0 := by
  refine ⟨?_,?_,?_,hp⟩
  · rw [frozen_metric h]
    exact Graph.Coefficient.ambient_bounds h.toData hg _
  · intro i
    exact (norm_zero (E := RicciCoordinates.Mat 3)).le
  · exact (norm_zero (E := RicciCoordinates.Mat 3)).le

theorem frozen_eq (ij : Fin 2 × Fin 2) (w : Source) :
    fields g k (some ij) w = (pick (some ij) ∘L outputs) (coeff (frozen g w)) := by
  have he := (Graph.Coefficient.coeff_apply (frozen_mem h w)).1
  rw [Graph.Coefficient.gram,frozen_metric h] at he
  exact (congrArg (fun A : RicciCoordinates.Mat 2 => A ij.1 ij.2) he).symm

theorem frozen_derivative (ij : Fin 2 × Fin 2) (l : List Letter) (hl : ∀ i ∈ l, i.isP)
    (w : Source) :
    directional (l.map Letter.dir) (fields g k (some ij)) w =
      (pick (some ij) ∘L outputs)
        (directional (l.map (inject ∘ Letter.dir)) coeff (frozen g w)) := by
  induction l generalizing w with
  | nil => exact frozen_eq h ij w
  | cons i l ih =>
    let L := pick (some ij) ∘L outputs
    let B := directional (l.map (inject ∘ Letter.dir)) coeff
    let A := directional (l.map Letter.dir) (fields g k (some ij))
    have ha : DifferentiableAt ℝ A w :=
      (Sobolev.directional_contDiff (fields_smooth h _) _).differentiable (by simp) w
    have hb : DifferentiableAt ℝ B (frozen g w) := coeff_diff _ (frozen_mem h w)
    have he : (fun t : ℝ => A (w + t • i.dir)) =
        fun t => (L ∘ B) (frozen g w + t • inject i.dir) := by
      funext t
      rw [← frozen_shift g w (hl _ List.mem_cons_self)]
      exact ih (fun j hj => hl _ (List.mem_cons_of_mem _ hj)) _
    have hd := (L.hasFDerivAt.comp (frozen g w) hb.hasFDerivAt).hasLineDerivAt (inject i.dir)
    change fderiv ℝ A w i.dir = L (fderiv ℝ B (frozen g w) (inject i.dir))
    rw [← ha.lineDeriv_eq_fderiv,lineDeriv,he]
    exact hd.lineDeriv

theorem pure_bound (hg : deviation g ≤ 1/4) (ij : Fin 2 × Fin 2)
    (l : List Letter) (hl : ∀ i ∈ l, i.isP) {w : Source} (hp : ‖direction w‖ ≤ 1) :
    |directional (l.map Letter.dir) (fields g k (some ij)) w| ≤ E l.length 1 0 := by
  let u := l.map (inject ∘ Letter.dir)
  let z := frozen g w
  have hz : z ∈ compactSet 1 0 := frozen_compact h hg hp
  rw [frozen_derivative h ij l hl,ContinuousLinearMap.comp_apply]
  refine (pick_le (some ij) _).trans ?_
  change ‖(directional u coeff z).fst.val‖ + |(directional u coeff z).snd| ≤ _
  rw [← Graph.Coefficient.output_norm]
  have he := Sobolev.directional_eq_iteratedFDeriv open_V
    (coeff_smooth.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl u.length))
    le_rfl u.get (compactSet_subset hz)
  rw [List.ofFn_get] at he
  rw [he]
  refine ((iteratedFDeriv ℝ u.length coeff z).le_opNorm _).trans ?_
  have hn : ∀ i, ‖u.get i‖ ≤ 1 := by
    intro i
    obtain ⟨j,_,hij⟩ := List.mem_map.mp (show u.get i ∈ l.map (inject ∘ Letter.dir)
      from List.get_mem u i)
    rw [← hij]
    exact inject_norm j
  refine (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hn i))).trans ?_
  exact (Graph.Coefficient.magnitude_le u.length hz).trans_eq
    (congrArg (fun n => E n 1 0) (show u.length = l.length from List.length_map _))

end Curvature.Parabolic.Continuation.ForcingFive
