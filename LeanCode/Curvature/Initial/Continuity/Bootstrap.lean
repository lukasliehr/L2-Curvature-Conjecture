import Curvature.Initial.Continuity.Geometry
import Curvature.Initial.Continuity.Image
import Curvature.Initial.Local.Maximal.Basic

/-!
# Bootstrap assumptions on closed prefixes of a maximal graph

Definition 45.3, `st:initial-cont:bootstrap`. The time supremum is
pointwise over all closed slices, and the bulk infinity norm is the
essential supremum in metric volume. The incoming solution carries
its own maximal interval independently of the size certificate.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.Continuity
open Parabolic.Graph
open Parabolic.Continuation (domain)

abbrev Incoming (g k : Field) (S : WithTop ℝ) :=
  Local.Maximal g k (-2) (fun _ => 0) S

variable {g k : Field} {S : WithTop ℝ} {b : ℝ}

theorem incoming_prefix (u : Incoming g k S) (hb : b ∈ Icc (-2:ℝ) 2)
    (hS : (b : WithTop ℝ) < S) : Prefix b u.solution.f u.solution.dt := by
  refine ⟨hb.1,hb.2,fun y => by simpa using u.initial y,fun w hw =>
    u.speed w.1 ⟨hw.1.1,(WithTop.coe_le_coe.mpr hw.1.2).trans_lt hS⟩ w.2,?_⟩
  obtain ⟨c,hc,hc'⟩ := Local.Maximal.later hS
  have hi := Local.Maximal.domain_prefix
    (show c ∈ domain (-2) S from ⟨hb.1.trans hc.le,hc'⟩)
  exact ⟨c,hb.1.trans_lt hc,hc.le,(Local.Maximal.joint u.solution.path).mono
    (prod_mono hi Subset.rfl),fun t ht y =>
      (u.solution.regular.time.derivative t (hi ht) y).mono hi⟩

def bulk (b : ℝ) (g : Field) (f : Label → ℝ) (p : ℝ≥0∞) (F : Label → ℝ) :=
  eLpNorm (F ∘ labels (times b) f) p ((dV g).restrict (region b f))

def leafSup (b : ℝ) (g : Field) (f : Label → ℝ) (p : ℝ≥0∞) (F : Label → ℝ) :=
  ⨆ s ∈ times b, eLpNorm (fun y => F (s,y)) p (area g f s)

def low (b c : ℝ) (g : Field) (f dt : Label → ℝ) :=
  leafSup b g f 2 (fun w => a g f dt w - 1) +
  leafSup b g f 2 (gradLength c g f dt) +
  bulk b g f ⊤ (fun w => a g f dt w - 1) +
  bulk b g f 2 (tangentLength c g f dt) +
  bulk b g f 2 (gauss g f)

def high (b c : ℝ) (g : Field) (f dt : Label → ℝ) :=
  bulk b g f 2 (thetaLength c g f dt)

structure Bootstrap (u : Incoming g k S) (ε D b : ℝ) : Prop where
  constant : 1 ≤ D
  interval : b ∈ Icc (-2:ℝ) 2
  before : (b : WithTop ℝ) < S
  slope : ∀ w ∈ box b, ‖Parabolic.Graph.slope u.solution.f w‖ ≤ 1
  lapse : ∀ w ∈ box b, a g u.solution.f u.solution.dt w ∈ Icc (3/4:ℝ) (5/4)
  first : low b (incoming_prefix u interval before).cap g u.solution.f u.solution.dt ≤
    ENNReal.ofReal (D*ε)
  second : high b (incoming_prefix u interval before).cap g u.solution.f u.solution.dt ≤
    ENNReal.ofReal (D^2*ε)

theorem bulk_zero {f dt : Label → ℝ} (hp : Prefix b f dt) {F : Label → ℝ} (p : ℝ≥0∞)
    (h : ∀ w ∈ box b, F w = 0) : bulk b g f p F = 0 := by
  have he : F ∘ labels (times b) f =ᵐ[(dV g).restrict (region b f)] 0 :=
    (ae_restrict_mem hp.closed_region.measurableSet).mono fun _ hx => h _ (labels_mem hx)
  rw [bulk,eLpNorm_congr_ae he,eLpNorm_zero]

theorem leafSup_zero {f : Label → ℝ} {F : Label → ℝ} (p : ℝ≥0∞)
    (h : ∀ w ∈ box b, F w = 0) : leafSup b g f p F = 0 := by
  apply le_zero_iff.mp
  refine iSup₂_le fun s hs => ?_
  have he : (fun y => F (s,y)) = 0 := funext fun _ => h _ ⟨hs,trivial⟩
  rw [he,eLpNorm_zero]

end Curvature.Initial.Continuity
