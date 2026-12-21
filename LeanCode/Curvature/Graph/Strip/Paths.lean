import Curvature.Graph.Strip.Basic
import Curvature.Graph.ExactH.Jet

/-!
# The wave paths over the enlarged label sets

Use the extensions of the actual collar charts. They carry explicit
spatial inverses on an open neighbourhood of the closed strip.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.Strip
open Harmonic (X)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Einstein (point spacetime)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : A) (i : Index Z)

def spatial := Z.D.Ymap O.W.Q α (key Z i)
def reverse := Z.D.Xmap O.W.Q α (key Z i)
def path : Graph.WaveMap := fun z => point z.1 (spatial O α i z)
def matrix := Z.D.G O.W.Q α (key Z i)
def metric : Graph.MetricField := Einstein.metric (matrix O α i)

theorem time (z : Param) : path O α i z 0 = z.1 := rfl

theorem end_matrix : matrix O α none = O.W.Q.G α none := Z.D.end_metric O.W.Q α

theorem label_path {t : ℝ} (ht : t ∈ times Z) {x : X} (hx : x ∈ Labels.extended Z.selection i) :
    let q : WaveAtlas.OpenSlab Z.c.a Y :=
      (⟨t,time_extended Z ht⟩,(Labels.label Z.selection i).symm x)
    q ∈ O.W.source Z.D α (key Z i) ∧ O.W.extended Z.D α (key Z i) q = path O α i (t,x) := by
  intro q
  have hm : q.2 ∈ Z.D.domain (key Z i) := source Z i hx
  refine ⟨(O.W.source_eq Z.D α (key Z i)).symm.le hm,?_⟩
  rw [WaveAtlas.Construction.Family.extended,
    Z.D.chart_apply O.W.Q Z.c.a_pos α (key Z i) q hm,same_label]
  change point t (Z.D.Ymap O.W.Q α (key Z i) (t,Labels.label Z.selection i
    ((Labels.label Z.selection i).symm x))) = _
  rw [(Labels.label Z.selection i).right_inv (Labels.extended_target Z.selection i hx)]
  rfl

theorem path_smooth : ContDiffOn ℝ ∞ (path O α i) (Einstein.NormalFlow.box Z.c.T univ) :=
  spacetime.contDiff.comp_contDiffOn
    (contDiffOn_fst.prodMk (Z.D.Ymap_smooth O.W.Q α (key Z i)))

theorem left {t : ℝ} (ht : t ∈ times Z) (x : X) :
    reverse O α i (t,spatial O α i (t,x)) = x :=
  Z.D.inverse_forward O.W.Q α (key Z i) (time_flow Z ht) x

theorem right {t : ℝ} (ht : t ∈ times Z) (x : X) :
    spatial O α i (t,reverse O α i (t,x)) = x :=
  Z.D.forward_inverse O.W.Q α (key Z i) (time_flow Z ht) x

theorem invertible {t : ℝ} (ht : t ∈ times Z) (x : X) :
    (fderiv ℝ (fun y => spatial O α i (t,y)) x).IsInvertible := by
  let f := fun y => spatial O α i (t,y)
  let g := fun y => reverse O α i (t,y)
  have ho : IsOpen (Einstein.NormalFlow.box Z.c.T (univ : Set X)) := isOpen_Ioo.prod isOpen_univ
  have hm (y : X) : (t,y) ∈ Einstein.NormalFlow.box Z.c.T univ := ⟨time_flow Z ht,trivial⟩
  have hf : DifferentiableAt ℝ f x :=
    (((Z.D.Ymap_smooth O.W.Q α (key Z i)).contDiffAt (ho.mem_nhds (hm x))).differentiableAt
      (by simp)).comp x (hasFDerivAt_prodMk_right t x).differentiableAt
  have hg : DifferentiableAt ℝ g (f x) :=
    (((Z.D.Xmap_smooth O.W.Q α (key Z i)).contDiffAt (ho.mem_nhds (hm (f x)))).differentiableAt
      (by simp)).comp (f x) (hasFDerivAt_prodMk_right t (f x)).differentiableAt
  have hl : g ∘ f = id := funext (left O α i ht)
  have hr : f ∘ g = id := funext (right O α i ht)
  have he := (hg.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  rw [hl,fderiv_id] at he
  have hf' : HasFDerivAt f (fderiv ℝ f x) (g (f x)) := by
    rw [show g (f x) = x from left O α i ht x]
    exact hf.hasFDerivAt
  have he' := (hf'.comp (f x) hg.hasFDerivAt).fderiv
  rw [hr,fderiv_id] at he'
  exact ContinuousLinearMap.IsInvertible.of_inverse he'.symm he.symm

theorem displacement {t : ℝ} (ht : t ∈ times Z) (x : X) :
    ‖spatial O α i (t,x)-x‖ ≤ Z.c.C * width Z ∧ Z.c.C * width Z ≤ r/32 := by
  refine ⟨(O.bounds α (key Z i) (time_extended Z ht) x).1.trans ?_,(bounds Z).2.2.1⟩
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ht) (zero_le_one.trans Z.c.C_ge)

theorem on_ball (j : ↥Z.selection.chosen) {t : ℝ} (ht : t ∈ times Z) {x : X}
    (hx : x ∈ Labels.extended Z.selection (some j)) :
    spatial O α (some j) (t,x) ∈ ball (0:X) (3*r/2) := by
  obtain ⟨h₁,h₂⟩ := displacement O α (some j) ht x
  have hx' : ‖x‖ < 5*r/4 := mem_ball_zero_iff.mp hx
  exact mem_ball_zero_iff.mpr (by linarith [norm_sub_norm_le (spatial O α (some j) (t,x)) x,
    L.r_mem.1])

theorem on_end {t : ℝ} (ht : t ∈ times Z) {x : X} (hx : x ∈ Labels.extended Z.selection none) :
    spatial O α none (t,x) ∈ Weighted.exterior (2*Z.params.R') :=
  O.W.far_end Z.D α (time_extended Z ht) hx

theorem wave_region {t : ℝ} (ht : t ∈ times Z) {x : X}
    (hx : x ∈ Labels.extended Z.selection i) :
    path O α i (t,x) ∈ Einstein.NormalFlow.slab (2*Z.c.a) (Z.D.vacuumRegion (key Z i)) := by
  cases i with
  | none =>
    apply Einstein.NormalFlow.point_mem.mpr
    refine ⟨time_extended Z ht,?_⟩
    exact lt_trans (show Z.params.R'+1 < 2*Z.params.R' by
      linarith [Z.params.R_ge,Z.params.end_ge]) (on_end O α ht hx)
  | some j =>
    apply Einstein.NormalFlow.point_mem.mpr
    refine ⟨time_extended Z ht,?_⟩
    exact lt_trans (mem_ball_zero_iff.mp (on_ball O α j ht hx))
      (by linarith [L.r_mem.1] : 3*r/2 < 13*r/8)

end Curvature.Graph.Strip
