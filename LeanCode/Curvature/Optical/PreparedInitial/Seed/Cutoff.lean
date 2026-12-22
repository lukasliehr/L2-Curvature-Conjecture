import Curvature.Optical.PreparedInitial.Seed.Basic

/-!
# Mixed jets at the two cutoff spheres

In `st:fm096-2:cap-seed` the angular coordinates below may be any
smooth parametrization. The ordinary total derivatives in the product
variables include all spatial and angular slots. Equality on an open
region passes to its boundary by continuity at the point in question.
-/

open Filter Metric Set Manifold
open scoped ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.PreparedInitial.Seed

open Curvature.Initial
open Parabolic.Graph (Ambient)
open Angular (Sphere)
open Annulus (CutoffInput Parameters)
open StripSelection (Frame)
open SelectedAngular (jet)
open ForcedStrip (Direction)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))
local notation "R" => 𝓘(ℝ,ℝ)

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : Ambient} {w : Sphere} {θ : Z → Sphere} {a : Z}

private theorem mixed {f g : Ambient × Sphere → ℝ} {V : Set Ambient}
    (hθ : ContMDiffAt 𝓘(ℝ,Z) (𝓡 2) ∞ θ a)
    (hf : ContMDiffAt I R ∞ f (x,θ a)) (hg : ContMDiffAt I R ∞ g (x,θ a))
    (ho : IsOpen V) (hx : x ∈ closure V) (he : ∀ y ∈ V, ∀ b, f (y,b) = g (y,b)) (m : ℕ) :
    iteratedFDeriv ℝ m (fun r : Ambient × Z => f (r.1,θ r.2)) (x,a) =
      iteratedFDeriv ℝ m (fun r : Ambient × Z => g (r.1,θ r.2)) (x,a) := by
  let L : Ambient × Z → Ambient × Sphere := fun r => (r.1,θ r.2)
  have hl : ContMDiffAt 𝓘(ℝ,Ambient × Z) I ∞ L (x,a) :=
    contDiff_fst.contMDiff.contMDiffAt.prodMk
      (hθ.comp (x,a) contDiff_snd.contMDiff.contMDiffAt)
  have hm := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have hc : (x,a) ∈ closure (V ×ˢ (univ : Set Z)) := by
    rw [closure_prod_eq,closure_univ]
    exact ⟨hx,trivial⟩
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hc
  have hh : EqOn (f ∘ L) (g ∘ L) (V ×ˢ univ) := fun r hr => he _ hr.1 _
  refine tendsto_nhds_unique_of_eventuallyEq
    (((hf.comp (x,a) hl).contDiffAt.continuousAt_iteratedFDeriv hm).continuousWithinAt
      (s := V ×ˢ univ))
    ((hg.comp (x,a) hl).contDiffAt.continuousAt_iteratedFDeriv hm).continuousWithinAt ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact ((hh.eventuallyEq_of_mem ((ho.prod isOpen_univ).mem_nhds hr)).iteratedFDeriv ℝ m).eq_of_nhds

namespace Choices

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    (P : Choices p) (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) (B : Frame)

local notation "F" => P.graph D hs B
local notation "C" => Bounds.deviation (P.U D hs B)

theorem correction_smooth : ContMDiff I R ∞ C :=
  (P.smooth D hs B).sub Inversion.flat_smooth_phase

theorem correction (x : Ambient) (w : Sphere) :
    C (x,w) = P.spatial.φ x * CutoffData.R F (x,w) :=
  SelectedCutoff.deviation _ _ _ _

theorem correction_angular (d : Direction w) (m : ℕ) (x : Ambient) :
    jet C w d m x = P.spatial.φ x * jet (CutoffData.R F) w d m x :=
  congrFun (SelectedCutoff.jet_mul (P.strip.uniform D hs) B P.spatial w d m) x

theorem core_jets (hθ : ContMDiffAt 𝓘(ℝ,Z) (𝓡 2) ∞ θ a) (hx : ‖x‖ ≤ 5/4) (m : ℕ) :
    iteratedFDeriv ℝ m (fun r : Ambient × Z => C (r.1,θ r.2)) (x,a) =
      iteratedFDeriv ℝ m (fun r : Ambient × Z => CutoffData.R F (r.1,θ r.2)) (x,a) := by
  have hi : (x,θ a) ∈ (F).interiorSet :=
    P.margin D hs B _ (mem_ball_zero_iff.mpr (by linarith))
  have hR : ContMDiffAt I R ∞ (CutoffData.R F) (x,θ a) :=
    ((P.joint D hs B).contMDiffAt ((StripSelection.s2 _ _).open_interior.mem_nhds hi)).sub
      (Inversion.flat_smooth_phase _)
  have hm : x ∈ closure (ball (0:Ambient) (5/4)) := by
    rw [closure_ball _ (by norm_num : (5:ℝ)/4 ≠ 0),mem_closedBall_zero_iff]
    exact hx
  refine mixed hθ (P.correction_smooth D hs B _) hR isOpen_ball hm ?_ m
  intro y hy b
  rw [P.correction,P.spatial.one _ (mem_ball_zero_iff.mp hy).le,one_mul]

theorem exterior_jets (hθ : ContMDiffAt 𝓘(ℝ,Z) (𝓡 2) ∞ θ a) (hx : 3/2 ≤ ‖x‖) (m : ℕ) :
    iteratedFDeriv ℝ m (fun r : Ambient × Z => C (r.1,θ r.2)) (x,a) = 0 := by
  have hm : x ∈ closure (closedBall (0:Ambient) (3/2))ᶜ := by
    rw [closure_compl,interior_closedBall _ (by norm_num : (3:ℝ)/2 ≠ 0)]
    simpa [mem_ball] using hx
  have he (y : Ambient) (hy : y ∈ (closedBall (0:Ambient) (3/2))ᶜ) (b : Sphere) :
      C (y,b) = 0 := by
    have h : 3/2 < ‖y‖ := lt_of_not_ge (fun h => hy (mem_closedBall_zero_iff.mpr h))
    rw [P.correction,P.spatial.zero _ h.le,zero_mul]
  simpa only [iteratedFDeriv_fun_zero,Pi.zero_apply] using
    mixed (g := fun _ => 0) hθ (P.correction_smooth D hs B _) contMDiffAt_const
      isClosed_closedBall.isOpen_compl hm he m

end Choices
end Curvature.Optical.PreparedInitial.Seed
