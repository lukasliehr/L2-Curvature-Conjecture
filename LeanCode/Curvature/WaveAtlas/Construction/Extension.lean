import Curvature.WaveAtlas.Construction.Derivatives

/-!
# Extensions to the wider time and label domains

Steps 2 and 4 of Theorem 132.29. The larger charts and the domain
of the smooth vacuum extension are specified independently. On the
end both the inverse image condition and the fixed spatial buffer
are obtained from the uniform displacement estimate.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Module TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas.Construction.Family

open Harmonic (X)
open Einstein (point spacetime spacePart)
open Weighted (exterior)
local notation "S₃" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S₃ ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M H t : ℝ} {N N₁ : ℕ} {L : Layout Y r R N} {E : Layout Y r H N₁}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {c : Constants L Λ M}
    (W : Family c P) (D : Assignments L E) (α : A) (k : D.Label)

def extended := D.chart W.Q c.a c.a_pos α k

def source : Opens (OpenSlab c.a Y) :=
  ⟨(W.extended D α k).source,(W.extended D α k).open_source⟩

def target : Opens Einstein.X :=
  ⟨(W.extended D α k).target,(W.extended D α k).open_target⟩

def diffeo : W.source D α k ≃ₘ^∞⟮A₄,D₄⟯ W.target D α k where
  toEquiv := (W.extended D α k).toHomeomorphSourceTarget.toEquiv
  contMDiff_toFun := by
    refine (ContMDiff.subtypeVal_comp_iff (W.target D α k) _).mp ?_
    exact (D.chart_smooth W.Q c.a_pos α k).comp_contMDiff contMDiff_subtype_val (fun x => x.property)
  contMDiff_invFun := by
    refine (ContMDiff.subtypeVal_comp_iff (W.source D α k) _).mp ?_
    exact (D.chart_inverse_smooth W.Q c.a_pos α k).comp_contMDiff
      contMDiff_subtype_val (fun x => x.property)

theorem source_eq : (W.source D α k : Set (OpenSlab c.a Y)) = {q | q.2 ∈ D.domain k} :=
  D.chart_source W.Q c.a_pos c.twice_lt α k

theorem diffeo_apply (q : W.source D α k) :
    (W.diffeo D α k q).val = point q.val.1.val (D.Ymap W.Q α k (q.val.1.val,D.ψ k q.val.2)) :=
  D.chart_apply W.Q c.a_pos α k q.val ((W.source_eq D α k).le q.property)

theorem represents (p : OpenSlab c.a Y) (hp : p.2 ∈ D.domain k)
    (u v : TangentSpace A₄ p) :
    (W.product α).d.metric p u v = Einstein.metric (D.G W.Q α k) (W.extended D α k p)
      (mvfderiv A₄ (W.extended D α k) p u) (mvfderiv A₄ (W.extended D α k) p v) :=
  D.pull W.Q c.a_pos c.twice_lt α k (W.product α).representation p hp u v

theorem harmonic (p : OpenSlab c.a Y) (hp : p.2 ∈ D.domain k) (i : Fin 4) :
    (W.product α).d.smooth.wave (fun q => W.extended D α k q i) p = 0 :=
  D.harmonic W.Q c.a_pos c.twice_lt c.T_speed α k (W.product α).representation p hp i

theorem wave_on_target {z : Einstein.X} (hz : z ∈ W.target D α k) : D.WaveAt W.Q α k z :=
  D.target_wave W.Q c.a_pos c.twice_lt c.T_speed α k hz

theorem extension : ContDiffOn ℝ ∞ (D.G W.Q α k)
    (Einstein.NormalFlow.slab (2*c.a) (D.vacuumRegion k)) ∧
    ∀ z ∈ Einstein.NormalFlow.slab (2*c.a) (D.vacuumRegion k), D.WaveAt W.Q α k z := by
  refine ⟨(D.metric_smooth W.Q α k).mono (fun z hz => ?_),
    D.extension W.Q c.a_pos c.twice_lt α k⟩
  exact Ioo_subset_Ioo (by linarith [c.a_pos,c.twice_lt] : -(2*c.T) ≤ -(2*c.a))
    (by linarith [c.a_pos,c.twice_lt]) hz.1

theorem ball_image (i : Index r H N₁) (ht : t ∈ Ioo (-(2*c.a)) (2*c.a)) :
    MapsTo (point t) (ball (0:X) (9*r/8)) (W.target D α (some i)) :=
  D.ball_target W.Q c.a_pos c.twice_lt c.T_speed α ht i

theorem end_image (ht : t ∈ Ioo (-(2*c.a)) (2*c.a)) :
    MapsTo (point t) (exterior (H+6+1)) (W.target D α none) :=
  D.end_target W.Q c.a_pos c.twice_lt c.T_speed α ht

omit [IsManifold S₃ ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
  [NoncompactSpace Y] in
theorem ball_margin (i : Index r H N₁) (ht : t ∈ Icc (-c.a) c.a)
    {x : X} (hx : x ∈ closedBall (0:X) (3*r/2)) :
    point t x ∈ Einstein.NormalFlow.slab (2*c.a) (D.vacuumRegion (some i)) := by
  apply Einstein.NormalFlow.point_mem.mpr
  rw [mem_closedBall,dist_zero_right] at hx
  exact ⟨⟨by linarith [ht.1,c.a_pos],by linarith [ht.2,c.a_pos]⟩,
    show ‖x‖ < 13*r/8 by linarith [L.r_mem.1]⟩

theorem end_margin (ht : t ∈ Ioo (-c.a) c.a) {x y : X} (hx : x ∈ exterior (2*(H+6)))
    {s : ℝ} (hs : |s-t| < c.a) (hy : ‖y-x‖ < (H+6)-1) :
    point s y ∈ W.target D α none := by
  have ht' : s ∈ Ioo (-(2*c.a)) (2*c.a) := by
    rw [abs_lt] at hs
    constructor <;> linarith [ht.1,ht.2,hs.1,hs.2]
  apply W.end_image D α ht'
  change H+6+1 < ‖y‖
  have he := norm_sub_norm_le x y
  rw [norm_sub_rev] at he
  linarith [show 2*(H+6) < ‖x‖ from hx]

theorem far_end (ht : t ∈ Ioo (-(2*c.a)) (2*c.a)) {x : X} (hx : x ∈ exterior (3*(H+6)-1)) :
    D.Ymap W.Q α none (t,x) ∈ exterior (2*(H+6)) := by
  let y := D.Ymap W.Q α none (t,x)
  have he := norm_sub_norm_le x y
  rw [norm_sub_rev] at he
  have hd : ‖y-x‖ < r/16 := (D.drift W.Q c.twice_lt c.T_speed α none ht x).1
  change 2*(H+6) < ‖y‖
  linarith [show 3*(H+6)-1 < ‖x‖ from hx,E.R_ge,L.r_mem.2]

end Curvature.WaveAtlas.Construction.Family
