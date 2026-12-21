import Curvature.Parabolic.GraphSetting.Spatial
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Time derivatives and the graph phase

A single supplied time derivative is used both in the graph
equation and in the transported lapse. On a singleton it comes
from a common extension. No extension is needed on empty or
nondegenerate intervals.
-/

open Filter Set Function
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Graph

structure TimeExtension (f dt : Label → ℝ) (s : ℝ) where
  domain : Set ℝ
  isOpen : IsOpen domain
  mem : s ∈ domain
  value : Label → ℝ
  agrees : ∀ y, value (s,y) = f (s,y)
  regular : ∀ y, ContDiffOn ℝ 1 (fun t => value (t,y)) domain
  derivative : ∀ y, HasDerivAt (fun t => value (t,y)) (dt (s,y)) s

structure TimeRegular (J : Set ℝ) (f dt : Label → ℝ) : Prop where
  interval : J.OrdConnected
  continuous : ContinuousOn dt (strip J)
  derivative : ∀ t ∈ J, ∀ y, HasDerivWithinAt (fun s => f (s,y)) (dt (t,y)) J t
  singleton : ∀ t, J = {t} → Nonempty (TimeExtension f dt t)

def equation (g k : Field) (J : Set ℝ) (f dt : Label → ℝ) : Prop :=
  EqOn dt (rhs g k f) (strip J)

def image (J : Set ℝ) (f : Label → ℝ) : Set Ambient := Φ f '' strip J

def labels (J : Set ℝ) (f : Label → ℝ) := invFunOn (Φ f) (strip J)

def phase (c : ℝ) (J : Set ℝ) (f : Label → ℝ) (x : Ambient) :=
  c + (labels J f x).1

def lapse (g : Field) (J : Set ℝ) (f dt : Label → ℝ) (x : Ambient) :=
  dt (labels J f x) / weight g f (labels J f x)

variable {J : Set ℝ} {f dt : Label → ℝ}

theorem labels_mem {x : Ambient} (hx : x ∈ image J f) : labels J f x ∈ strip J :=
  invFunOn_mem hx

theorem labels_right {x : Ambient} (hx : x ∈ image J f) : Φ f (labels J f x) = x :=
  invFunOn_eq hx

namespace TimeRegular

variable (h : TimeRegular J f dt) (hp : ∀ w ∈ strip J, 0 < dt w)
include h hp

theorem strictMono (y : Plane) : StrictMonoOn (fun t => f (t,y)) J := by
  refine strictMonoOn_of_deriv_pos h.interval.convex
    (fun t ht => (h.derivative t ht y).continuousWithinAt) ?_
  intro t ht
  rw [((h.derivative t (interior_subset ht) y).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)).deriv]
  exact hp _ ⟨interior_subset ht,mem_univ _⟩

theorem injective : InjOn (Φ f) (strip J) := by
  rintro ⟨s,x⟩ hs ⟨t,y⟩ ht he
  obtain ⟨hx,hxy⟩ : x = y ∧ f (s,x) = f (t,y) := point_inj he
  subst y
  exact Prod.ext ((h.strictMono hp x).injOn hs.1 ht.1 hxy) rfl

theorem labels_left {w : Label} (hw : w ∈ strip J) : labels J f (Φ f w) = w :=
  (h.injective hp).leftInvOn_invFunOn hw

theorem phase_apply (c : ℝ) {w : Label} (hw : w ∈ strip J) :
    phase c J f (Φ f w) = c + w.1 := by rw [phase,h.labels_left hp hw]

theorem lapse_apply (g : Field) {w : Label} (hw : w ∈ strip J) :
    lapse g J f dt (Φ f w) = dt w / weight g f w := by rw [lapse,h.labels_left hp hw]

theorem lapse_pos {g : Field} (hg : ∀ x, (g x).PosDef) {x : Ambient} (hx : x ∈ image J f) :
    0 < lapse g J f dt x := by
  obtain ⟨w,hw,rfl⟩ := hx
  rw [h.lapse_apply hp g hw]
  exact div_pos (hp w hw) (W_pos (hg _) _)

theorem level (c t : ℝ) (ht : t ∈ J) :
    {x ∈ image J f | phase c J f x = c + t} = range (fun y => Φ f (t,y)) := by
  ext x
  constructor
  · rintro ⟨⟨⟨s,y⟩,hs,rfl⟩,he⟩
    rw [h.phase_apply hp c hs] at he
    have hh : s = t := add_left_cancel he
    exact ⟨y,by rw [hh]⟩
  · rintro ⟨y,rfl⟩
    have hw : (t,y) ∈ strip J := ⟨ht,mem_univ _⟩
    exact ⟨mem_image_of_mem _ hw,h.phase_apply hp c hw⟩

end TimeRegular
end Curvature.Parabolic.Graph
