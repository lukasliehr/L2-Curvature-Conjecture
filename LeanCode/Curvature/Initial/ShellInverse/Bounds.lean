import Curvature.Initial.ShellInverse.Basic

/-!
# A common rotation and coordinate bound

The Cartesian variable ranges in a compact ball and the angle
in one of six compact chart cores. Include all derivatives of
the evaluated transpose map in the finite maximum. This gives
one bound before any graph, cutoff datum or frame is fixed.
-/

open Filter Metric Set Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ShellInverse
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ horizontal vertical)
open Local.Rotation (Index)
open RotationCharts (Q coords)
open Strip (Uniform)
open StripSelection (Frame phase)
open ForcedStrip (Phase)
open SelectedAngular (Seed)
open CutoffData (R)
open InverseJets (Source Target Letter Restricted coordinates arguments xAxis parameterAxis)
open ShellAngular (family)
open OverlapCylinder (shell center)
open Sobolev (axis MultiIndex)
open Continuity (box times)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {η D CL CG : ℝ} {g k : Field} (U : Uniform η D CL CG g k) (B : Frame)
    (i : Index) {l : Plane} {x : Ambient} {w : Sphere}

def compact (i : Index) := closedBall (0:Ambient) (25/16:ℝ) ×ˢ coords i

theorem compact_set : IsCompact (compact i) :=
  (isCompact_closedBall _ _).prod (RotationCharts.coords_compact i)

theorem compact_inside : compact i ⊆ region := by
  intro z hz
  exact ⟨mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans_lt (by norm_num)),
    RotationCharts.coords_inside i hz.2⟩

theorem mem_region (hl : l ∈ coords i) (hx : x ∈ shell) : (x,l) ∈ region :=
  compact_inside i ⟨mem_closedBall_zero_iff.mpr hx.2,hl⟩

private theorem one_order (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ compact i, ‖iteratedFDeriv ℝ n (coordinates (Q i)) z‖ ≤ B := by
  have hc : ContDiffOn ℝ ∞ (coordinates (Q i)) region :=
    (InverseJets.coordinates_smooth (RotationCharts.Q_smooth i)).mono
      (fun _ hz => ⟨trivial,hz.2⟩)
  have he : ContinuousOn (iteratedFDeriv ℝ n (coordinates (Q i))) region :=
    (hc.continuousOn_iteratedFDerivWithin
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl n) open_region.uniqueDiffOn).congr
        (iteratedFDerivWithin_of_isOpen n open_region).symm
  obtain ⟨B,hB⟩ := (compact_set i).exists_bound_of_continuousOn (he.mono (compact_inside i))
  exact ⟨max 0 B,le_max_left ..,fun z hz => (hB z hz).trans (le_max_right ..)⟩

theorem uniform (j : ℕ) : ∃ L : ℝ, 1 ≤ L ∧ ∀ i : Index, ∀ n ≤ j+2,
    (∀ z ∈ compact i, ‖iteratedFDeriv ℝ n (coordinates (Q i)) z‖ ≤ L) ∧
    ∀ l ∈ coords i, RotationCharts.cost i n l ≤ L := by
  choose D hD hd using fun i (n : Fin (j+2+1)) => one_order i n
  obtain ⟨A,_,ha⟩ := RotationCharts.uniform (j+2)
  let C := ∑ i, ∑ n, D i n
  refine ⟨max 1 (max C A),le_max_left ..,fun i n hn => ⟨?_,?_⟩⟩
  · intro z hz
    let m : Fin (j+2+1) := ⟨n,Nat.lt_succ_of_le hn⟩
    refine (hd i m z hz).trans (le_trans ?_ ((le_max_left C A).trans (le_max_right ..)))
    exact (Finset.single_le_sum (f := D i) (fun n _ => hD i n) (Finset.mem_univ m)).trans
      (Finset.single_le_sum (f := fun i => ∑ n, D i n)
        (fun i _ => Finset.sum_nonneg fun n _ => hD i n) (Finset.mem_univ i))
  exact fun l hl => (ha i n hn l hl).trans ((le_max_right ..).trans (le_max_right ..))

def scale (j : ℕ) := (uniform j).choose

theorem scale_one (j : ℕ) : 1 ≤ scale j := (uniform j).choose_spec.1

theorem rotation_bound (j : ℕ) {n : ℕ} (hn : n ≤ j+2) (hl : l ∈ coords i) :
    RotationCharts.cost i n l ≤ scale j := ((uniform j).choose_spec.2 i n hn).2 l hl

theorem coordinate_bound (j : ℕ) (hl : l ∈ coords i) (hx : x ∈ shell)
    (n : ℕ) (_hn : 0 < n) (hn' : n ≤ j+2) (v : Fin n → Letter) :
    ‖InverseJets.jet (coordinates (Q i)) (x,l) v‖ ≤ 2 * scale j := by
  have hu (w : Letter) : ‖InverseJets.direction w‖ = 1 := by
    cases w <;> simp [InverseJets.direction,Prod.norm_def]
  have hb := ((uniform j).choose_spec.2 i n hn').1 (x,l)
    ⟨mem_closedBall_zero_iff.mpr hx.2,hl⟩
  refine ((iteratedFDeriv ℝ n (coordinates (Q i)) (x,l)).le_opNorm
    (InverseJets.direction ∘ v)).trans ?_
  simp only [Function.comp_apply,hu,Finset.prod_const_one,mul_one]
  exact hb.trans (le_mul_of_one_le_left (zero_le_one.trans (scale_one j)) one_le_two)

end Curvature.Initial.ShellInverse
