import Curvature.Registration.SmallGraph.Height
import Curvature.Analysis.Partition
import Curvature.Elliptic.LocalBackground.Cutoff

/-!
# The two cutoffs in the small graph construction

For `st:fe001-1:graphs` use the actual nested cylinders, and put the
second plateau on the compact inverse image of the closed ball of
radius 9/2 in the terminal chart.
-/

open Filter Set Metric
open scoped Topology Manifold ContDiff
noncomputable section

namespace Curvature.Registration.SmallGraph

open Harmonic (X)
open Scalar (Target)
open Einstein (point spacePart spacetime)

def closedCylinder (a r : ℝ) := {y : Target | |y 0| ≤ a ∧ ‖spacePart y‖ ≤ r}

theorem cylinder_open (a r : ℝ) : IsOpen (cylinder a r) :=
  (isOpen_lt spacetime.symm.continuous.fst.abs continuous_const).inter
    (isOpen_lt spacetime.symm.continuous.snd.norm continuous_const)

theorem cylinder_compact (a r : ℝ) : IsCompact (closedCylinder a r) := by
  have he : closedCylinder a r = spacetime '' (Icc (-a) a ×ˢ closedBall (0:X) r) := by
    ext y
    constructor
    · exact fun hy => ⟨(y 0,spacePart y),⟨abs_le.mp hy.1,mem_closedBall_zero_iff.mpr hy.2⟩,
        Einstein.point_spacePart y⟩
    · rintro ⟨⟨s,x⟩,⟨hs,hx⟩,rfl⟩
      exact ⟨abs_le.mpr hs,by simpa using mem_closedBall_zero_iff.mp hx⟩
  rw [he]
  exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image spacetime.continuous

theorem cylinder_closure (a r : ℝ) : closure (cylinder a r) ⊆ closedCylinder a r :=
  closure_minimal (fun _ hy => ⟨hy.1.le,hy.2.le⟩) (cylinder_compact a r).isClosed

theorem cylinders {a : ℝ} (ha : 0 < a) :
    closedCylinder (a/2) 4 ⊆ cylinder (3*a/4) 5 ∧
    closure (cylinder (3*a/4) 5) ⊆ interior (closedCylinder (7*a/8) (11/2)) ∧
    closedCylinder (7*a/8) (11/2) ⊆ cylinder a 6 ∧
    point (2*a) 0 ∉ closedCylinder (7*a/8) (11/2) ∧
    ∃ χ : Target → ℝ, ContDiff ℝ ∞ χ ∧ EqOn χ 1 (cylinder (3*a/4) 5) ∧
      tsupport χ ⊆ closedCylinder (7*a/8) (11/2) := by
  let U := cylinder (3*a/4) 5
  let V := cylinder (7*a/8) (11/2)
  have hc : IsCompact (closure U) := (cylinder_compact _ _).of_isClosed_subset
    isClosed_closure (cylinder_closure _ _)
  have hs : closure U ⊆ V := (cylinder_closure _ _).trans (fun _ hy =>
    ⟨hy.1.trans_lt (by linarith),hy.2.trans_lt (by norm_num)⟩)
  have ht : V ⊆ closedCylinder (7*a/8) (11/2) := fun _ hy => ⟨hy.1.le,hy.2.le⟩
  obtain ⟨χ,hχ,_,_,hp,W,_⟩ := euclidean_cutoff hc (cylinder_open _ _) hs
  obtain ⟨W,_,hu,he⟩ := W
  exact ⟨fun _ hy => ⟨hy.1.trans_lt (by linarith),hy.2.trans_lt (by norm_num)⟩,
    hs.trans (interior_maximal ht (cylinder_open _ _)),
    fun _ hy => ⟨hy.1.trans_lt (by linarith),hy.2.trans_lt (by norm_num)⟩,
    fun hy => by
      have hh : |2*a| ≤ 7*a/8 := hy.1
      linarith [le_abs_self (2*a)],
    χ,hχ,fun y hy => he y (hu (subset_closure hy)),hp.trans ht⟩

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    [T2Space N] [SecondCountableTopology N] [IsManifold 𝓘(ℝ,X) ∞ N]

def terminalBase (e : OpenPartialHomeomorph N X) : Set N :=
  e.symm '' closedBall 0 (9/2)

theorem terminal_plateau {e : OpenPartialHomeomorph N X} (he : e.target = ball 0 5) :
    IsCompact (terminalBase e) ∧ terminalBase e ⊆ e.source ∧
    ContinuousOn e.symm (closedBall 0 4) ∧
    MapsTo e.symm (closedBall 0 4) (interior (terminalBase e)) ∧
    ∃ κ : N → ℝ, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ κ ∧ HasCompactSupport κ ∧
      tsupport κ ⊆ e.source ∧ ∀ᶠ q in 𝓝ˢ (terminalBase e), κ q = 1 := by
  have hs : closedBall (0:X) (9/2) ⊆ e.target := by
    rw [he]; exact closedBall_subset_ball (by norm_num)
  have hs' : closedBall (0:X) 4 ⊆ ball 0 (9/2) := closedBall_subset_ball (by norm_num)
  have hc : IsCompact (terminalBase e) := (isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono hs)
  have hm : terminalBase e ⊆ e.source := image_subset_iff.mpr (fun _ hx => e.map_target (hs hx))
  have ho : IsOpen (e.source ∩ e ⁻¹' ball 0 (9/2)) :=
    e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
  have hu : e.source ∩ e ⁻¹' ball 0 (9/2) ⊆ terminalBase e :=
    fun p hp => ⟨e p,ball_subset_closedBall hp.2,e.left_inv hp.1⟩
  letI : SigmaCompactSpace N := Elliptic.LocalBackground.sigma_compact X
  obtain ⟨κ,hκ,_,hk,hp,U,hw,ht,h₁⟩ :=
    Elliptic.LocalBackground.compact_cutoff (E := X) hc e.open_source hm
  refine ⟨hc,hm,e.continuousOn_symm.mono (hs'.trans (ball_subset_closedBall.trans hs)),
    fun x hx => interior_maximal hu ho ?_,κ,hκ,hk,hp,?_⟩
  · have hh := hs (ball_subset_closedBall (hs' hx))
    exact ⟨e.map_target hh,show e (e.symm x) ∈ ball 0 (9/2) by rw [e.right_inv hh]; exact hs' hx⟩
  · filter_upwards [hw.mem_nhdsSet.mpr ht] with x hx using h₁ x hx

end Curvature.Registration.SmallGraph
