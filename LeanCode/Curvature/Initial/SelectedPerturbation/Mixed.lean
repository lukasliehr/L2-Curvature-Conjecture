import Curvature.Initial.SelectedPerturbation.Round

/-!
# Interchanging angular and spatial words on the buffer

The frame is fixed at the angular base point. All permutations
are performed on the open domain of the joint radial extension.
A single Cartesian word in the buffer array controls its whole
angular Hilbert norm.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Initial.SelectedPerturbation
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field)
open CapArea (Frame frame)
open Inversion (Seed Sign p q)
open Optical.NormalData (plus minus signs)
open Sobolev (axis directional)
open Coercivity (radial jet square size)
open PhysicalVelocity (angular derivative correction)
open FIO.Coercivity (AnnularBound)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {g h : Field} {u : Seed} {w : Sphere} {x : Space} {σ : Sign}
    {j n : ℕ} {a b C K ε : ℝ} {f : Sphere → ℝ}
local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

open Cap.Outer (lift horizontal spaceList angleList angleSlot smooth_lift)
open ShellRound (entry component length)

def word (u : Seed) (b : Fin n → Fin 3) (x : Space) (w : Sphere) :=
  directional (List.ofFn (axis ∘ b)) (fun y => u (y,w)) x

variable (hu : ContMDiff I 𝓘(ℝ,ℝ) ∞ u)
include hu

theorem word_eq (b : Fin n → Fin 3) (x : Space) :
    EqOn (fun v => directional ((List.ofFn b).map horizontal) (lift u) (x,v))
      (word u b x ∘ radial) ({0} : Set Space)ᶜ := by
  intro v hv
  dsimp only
  rw [Cap.Outer.spatial_slice_at (smooth_lift hu) _ v hv,List.map_ofFn]
  rfl

theorem word_regular (b : Fin n → Fin 3) (x : Space) : Regular (word u b x) := by
  have hc : ContDiffOn ℝ ∞
      (fun v => directional ((List.ofFn b).map horizontal) (lift u) (x,v)) ({0} : Set Space)ᶜ :=
    (Cap.Outer.smooth (smooth_lift hu) _).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz => hz)
  exact hc.congr (word_eq hu b x).symm

theorem commute (b : Fin n → Fin 3) (x : Space) (w : Sphere) (a : Fin j → Fin 2)
    (hj : j ≤ 2) :
    entry u w b a x = test (word u b x) (frame w) a := by
  have hf := smooth_lift hu
  have he := Cap.Outer.test_perm hf (frame w) (List.perm_append_comm
    (l₁ := spaceList (List.ofFn b)) (l₂ := angleList (List.ofFn a))) x
  rw [Cap.Outer.spatial_test hf,List.map_ofFn] at he
  have ha (y : Space) : Cap.Outer.test (frame w) (angleList (List.ofFn a)) (lift u)
      (y,w.val) = component u w a y := by
    have hh : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun z => u (y,z)) :=
      hu.comp (contMDiff_const.prodMk contMDiff_id)
    rw [Cap.Outer.angle_test hf]
    exact (test_eq (regular hh) _ a hj).symm
  rw [funext ha] at he
  refine he.trans ?_
  rw [Cap.Outer.test,List.map_append,Cap.Outer.append,spaceList,List.map_map]
  have hc := Cap.Outer.angle_test (Cap.Outer.smooth hf ((List.ofFn b).map horizontal))
    (frame w) (List.ofFn a) x
  refine hc.trans ?_
  rw [test_eq (word_regular hu b x) _ _ hj]
  exact (Sobolev.directional_congr ((word_eq hu b x).eventuallyEq_of_mem
    (isClosed_singleton.isOpen_compl.mem_nhds (show w.val ∈ ({0} : Set Space)ᶜ from
      ne_zero_of_mem_unit_sphere w))) _).eq_of_nhds

theorem size_word (b : Fin n → Fin 3) (x : Space) (w : Sphere) (hj : j ≤ 2) :
    size (word u b x) j w ≤ length u w n j x := by
  refine Real.sqrt_le_sqrt (le_trans ?_ (Finset.single_le_sum (f := fun z : Fin n → Fin 3 =>
    ∑ a : Fin j → Fin 2, entry u w z a x ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)))
  exact le_of_eq (Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) (commute hu b x w a hj).symm)

end Curvature.Initial.SelectedPerturbation
