import Curvature.Terminal.PreparedInput.Basic

/-!
# The incoming strip of a prepared input

Definition 131.19, `st:fm198-2:prepared`, the strip and the seed. The incoming height `f_ω(s,y)` is
a function of `y ∈ ω^⊥` that does not depend on the orthonormal basis in which the graph equation
is solved, and it is the maximal incoming graph of the auxiliary pair. The open strip is the region
`-2 < x·ω < f_ω(2,x-(x·ω)ω)`. The seed is the cutoff of the inverse time there and `x·ω` outside.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal

open Initial
open Angular (Sphere)
open Annulus (CutoffInput Parameters)
open Continuity (Incoming box times)
open Extension.Classical (Matrix3)
open ForcedStrip (Phase)
open Local (rotate)
open Parabolic.Graph (Ambient point)
open Sobolev (axis)
open StripSelection (Frame)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

/-- Every orthonormal basis of `ω^⊥` completed by `ω` occurs in a choice of bases. -/
theorem exists_frame {Q : Matrix3} (hQ : Qᵀ * Q = 1) {w : Sphere}
    (hw : euclideanOperator Q (axis 2) = w.val) : ∃ B : Frame, B.Q w = Q := by
  classical
  refine ⟨⟨Function.update Frame.standard.Q w Q,fun v => ?_,fun v => ?_⟩,Function.update_self ..⟩
  · rcases eq_or_ne v w with rfl | hv
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hv]
      exact Frame.standard.orthogonal v
  · rcases eq_or_ne v w with rfl | hv
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hv]
      exact Frame.standard.last v

section Phase

variable (F : Phase) (w : Sphere) {x y : Ambient}

/-- A point is its horizontal part plus its height. -/
theorem phase_split (x : Ambient) :
    euclideanOperator (F.Q w) (point (F.foot w x) 0) = x - ⟪x,w.val⟫ • w.val := by
  have h := EntireGraph.graph_eq (F.Q w) (fun _ => ⟪x,w.val⟫) (F.foot w x)
  rw [F.last w] at h
  have he : EntireGraph.F (F.Q w) (fun _ => ⟪x,w.val⟫) (F.foot w x) = x := by
    rw [← F.height w x]
    exact EntireGraph.project (F.orthogonal w) x
  rw [he] at h
  exact eq_sub_of_add_eq h.symm

theorem phase_foot (x : Ambient) : F.foot w (x - ⟪x,w.val⟫ • w.val) = F.foot w x := by
  rw [← phase_split F w x]
  exact EntireGraph.foot_right (F.orthogonal w) _ _

/-- The graph point over `y ∈ ω^⊥`. -/
theorem phase_point (hy : ⟪y,w.val⟫ = 0) (s : ℝ) :
    F.X w (s,F.foot w y) = y + F.f w (s,F.foot w y) • w.val := by
  have h := EntireGraph.graph_eq (F.Q w) (fun z => F.f w (s,z)) (F.foot w y)
  rw [F.last w] at h
  refine h.trans (congrArg (· + _) ?_)
  exact (phase_split F w y).trans (by rw [hy,zero_smul,sub_zero])

end Phase

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

namespace PreparedInput
variable {P : InputChoices p} (D : PreparedInput P)

/-- The strip graph of the auxiliary pair in chosen bases of `ω^⊥`. -/
def graph : Phase := P.seed.graph D.input D.strip_small Frame.standard

/-- The incoming height `f_ω(s,y)` for `y ∈ ω^⊥`. -/
def height (w : Sphere) (s : ℝ) (y : Ambient) : ℝ := D.graph.f w (s,D.graph.foot w y)

/-- The open strip, the image of `(-2,2) × ω^⊥` under `(s,y) ↦ y + f_ω(s,y)ω`. -/
def strip (w : Sphere) : Set Ambient :=
  (fun z : ℝ × Ambient => z.2 + D.height w z.1 z.2 • w.val) ''
    (Ioo (-2:ℝ) 2 ×ˢ {y | ⟪y,w.val⟫ = 0})

/-- The inverse time `u(x,ω)` on the closed strip. -/
def time : Ambient × Sphere → ℝ := D.graph.u

/-- The seed `U`. -/
def U : Inversion.Seed := P.seed.U D.input D.strip_small Frame.standard

/-- The seed is the one of every other choice of bases. -/
theorem U_basis (B : Frame) : D.U = P.seed.U D.input D.strip_small B :=
  P.seed.independent D.input D.strip_small Frame.standard B

/-- The inverse time on the strip, `u(y + f_ω(s,y)ω,ω) = s`, up to both closed ends. -/
theorem time_graph (w : Sphere) {s : ℝ} (hs : s ∈ Icc (-2:ℝ) 2) {y : Ambient}
    (hy : ⟪y,w.val⟫ = 0) : D.time (y + D.height w s y • w.val,w) = s := by
  rw [height,← phase_point D.graph w hy s]
  exact D.graph.u_X w (z := (s,D.graph.foot w y)) ⟨hs,trivial⟩

/-- The open strip is the interior region of the graph. -/
theorem strip_inside (w : Sphere) : D.strip w = D.graph.inside w := by
  ext x
  constructor
  · rintro ⟨⟨s,y⟩,⟨hs,hy⟩,rfl⟩
    have hb : ((s,D.graph.foot w y) : ℝ × _) ∈ box 2 := ⟨Ioo_subset_Icc_self hs,trivial⟩
    have he : y + D.height w s y • w.val = D.graph.X w (s,D.graph.foot w y) :=
      (phase_point D.graph w hy s).symm
    change y + D.height w s y • w.val ∈ _
    rw [he]
    exact ⟨D.graph.mem w hb,by rw [D.graph.u_X w hb]; exact hs⟩
  · rintro ⟨hx,ht⟩
    have hy : ⟪x - ⟪x,w.val⟫ • w.val,w.val⟫ = 0 := by
      rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
      ring
    refine ⟨(D.graph.u (x,w),x - ⟪x,w.val⟫ • w.val),⟨ht,hy⟩,?_⟩
    change (x - ⟪x,w.val⟫ • w.val) + D.graph.f w (_,D.graph.foot w _) • w.val = x
    rw [← phase_point D.graph w hy,phase_foot]
    exact D.graph.X_labels w hx

/-- The open image is `{x : -2 < x·ω < f_ω(2,x-(x·ω)ω)}`. -/
theorem strip_eq (w : Sphere) : D.strip w =
    {x | -2 < ⟪x,w.val⟫ ∧ ⟪x,w.val⟫ < D.height w 2 (x - ⟪x,w.val⟫ • w.val)} := by
  rw [strip_inside]
  ext x
  rw [D.graph.inside_iff,mem_setOf,height,phase_foot]

/-- The heights computed in any two choices of bases agree. -/
theorem height_basis (B : Frame) (w : Sphere) {s : ℝ} (hs : s ∈ Icc (-2:ℝ) 2) {y : Ambient}
    (hy : ⟪y,w.val⟫ = 0) :
    (P.seed.graph D.input D.strip_small B).f w (s,EntireGraph.foot (B.Q w) y) =
      D.height w s y := by
  let G := P.seed.graph D.input D.strip_small B
  let S := P.seed.strip.uniform D.input D.strip_small
  have hb : ((s,G.foot w y) : ℝ × _) ∈ box 2 := ⟨hs,trivial⟩
  let x := G.X w (s,G.foot w y)
  have hx : x ∈ G.S w := G.mem w hb
  have hm : x ∈ D.graph.S w :=
    (StripSelection.axes_region S Frame.standard (B.orthogonal w) (B.last w) x).mpr
      ((StripSelection.frame_region S B w x).mp hx)
  have hu : D.graph.u (x,w) = s :=
    (P.seed.inverse_agreement D.input D.strip_small Frame.standard B w hm).trans (G.u_X w hb)
  have he : x = y + G.f w (s,G.foot w y) • w.val := phase_point G w hy s
  have hf : D.graph.foot w x = D.graph.foot w y := by
    have h₁ : ⟪x,w.val⟫ = G.f w (s,G.foot w y) := G.height_X w _
    have h₂ : x - ⟪x,w.val⟫ • w.val = y := by rw [h₁,he]; exact add_sub_cancel_right _ _
    rw [← phase_foot D.graph w x,h₂]
  have hX := D.graph.X_labels w hm
  have h₃ := D.graph.height_X w (D.graph.labels w x)
  rw [hX] at h₃
  refine (G.height_X w (s,G.foot w y)).symm.trans (h₃.trans ?_)
  change D.graph.f w (D.graph.u (x,w),D.graph.foot w x) = _
  rw [hu,hf]
  rfl

/-- **The graph is the maximal incoming graph.** In every orthonormal basis `Q` with last vector
`ω`, every maximal incoming graph of the rotated auxiliary pair passes the time two and has the
heights `f_ω` on `[-2,2]`. No certificate of (A1) enters. -/
theorem height_unique {Q : Matrix3} (hQ : Qᵀ * Q = 1) (w : Sphere)
    (hw : euclideanOperator Q (axis 2) = w.val) {T : WithTop ℝ}
    (v : Incoming (rotate Q D.auxMetric) (rotate Q D.auxSecond) T) :
    ((2:ℝ) : WithTop ℝ) < T ∧ ∀ s ∈ Icc (-2:ℝ) 2, ∀ y : Ambient, ⟪y,w.val⟫ = 0 →
      v.solution.f (s,EntireGraph.foot Q y) = D.height w s y := by
  obtain ⟨B,rfl⟩ := exists_frame hQ hw
  let S := P.seed.strip.uniform D.input D.strip_small
  let M := S.member (B.Q w) (B.orthogonal w)
  have hT : S.S (B.Q w) = T := Local.Maximal.eq_endpoint M.graph v
  have h₂ : ((2:ℝ) : WithTop ℝ) < T := M.later.trans_eq hT
  refine ⟨h₂,fun s hs y hy => ?_⟩
  have hu := Local.Maximal.unique M.graph (Continuity.Rotation.prepared hQ S.local_data) v
  have hl : ((s:ℝ) : WithTop ℝ) ≤ ((2:ℝ) : WithTop ℝ) := WithTop.coe_le_coe.mpr hs.2
  exact (hu (show ((s,EntireGraph.foot (B.Q w) y) : ℝ × _) ∈ _ from
    ⟨⟨hs.1,lt_min (hl.trans_lt M.later) (hl.trans_lt h₂)⟩,trivial⟩)).symm.trans
      (D.height_basis B w hs hy)

end PreparedInput
end Curvature.Terminal
