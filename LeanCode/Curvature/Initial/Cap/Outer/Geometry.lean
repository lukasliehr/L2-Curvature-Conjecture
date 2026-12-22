import Curvature.Initial.Cap.Outer.Decay

/-!
# Comparing with a fixed metric at one spatial point

Lemma `st:fd096-3:outer-integrals`. The two reference metrics
can be used at every point. Only the comparison with the frozen
metric asks for two powers of decay in the metric value.
-/

open Filter MeasureTheory Set
open scoped Matrix.Norms.Frobenius ContDiff Topology Real ENNReal
noncomputable section

namespace Curvature.Initial.Cap.Outer
open Extension.Classical (Choices Setup)
open Annulus (CutoffInput Parameters)
open Parabolic.Graph (Field)
open Sobolev (directional axis)
open Angular (Sphere)
open RicciCoordinates (Mat grad)

theorem sub_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X → E) (v : E) (a : List I) (ha : 0 < a.length) :
    directional (a.map axis) (fun x => f x - v) = directional (a.map axis) f := by
  induction a using List.reverseRecOn with
  | nil => simp at ha
  | append_singleton a i _ =>
    rw [Annulus.Auxiliary.append,Annulus.Auxiliary.append]
    exact congrArg (directional (a.map axis)) (funext fun x => by
      rw [Annulus.Auxiliary.part,Annulus.Auxiliary.part,fderiv_sub_const])

variable {c : Choices} {S : Setup c} {p : Parameters S} {D : CutoffInput p}
    {G k : Field} {x : X} {r : ℝ} {M : Mat 3}

theorem Chosen.geometry (h : Chosen D G k) : Geometry G k (geometricCost p) D.d.η.toReal := by
  have hg := h.data.1
  have hu := geometricCost_pos p
  have hn : 0 ≤ D.d.η.toReal := ENNReal.toReal_nonneg
  refine ⟨hg.metric,hg.tensor,h.data.2,fun x hx =>
    ⟨(h.decay hx [] (by simp)).1,?_,?_⟩,fun x hx => ⟨?_,?_,?_⟩⟩
  · intro a ha hb
    rw [← sub_const G 1 a ha]
    exact (h.decay hx a hb).1
  · intro a ha
    exact (h.decay hx a (by omega)).2.2.trans (mul_le_of_le_one_right (by positivity) (weight_le x))
  · rw [sub_self,norm_zero]
    exact mul_nonneg (by positivity) (weight_pos x).le
  · intro a ha hb
    rw [← sub_const G 1 a ha]
    exact (h.decay hx a hb).2.1 ha
  · intro a ha
    exact (h.decay hx a (by omega)).2.2

theorem JetBound.dev (h : JetBound G k M x r) (a : List I) (ha : a.length ≤ 2) :
    ‖directional (a.map axis) (fun y => G y - M) x‖ ≤ r := by
  rcases Nat.eq_zero_or_pos a.length with he|he
  · rw [List.eq_nil_of_length_eq_zero he]
    exact h.1
  rw [sub_const G M a he]
  exact h.2.1 a he (by omega)

theorem JetBound.grad (h : JetBound G k M x r) (i : I) (a : List I) (ha : a.length ≤ 2) :
    ‖directional (a.map axis) (fun y => RicciCoordinates.grad G y i) x‖ ≤ r := by
  have hh := h.2.1 (a++[i]) (by simp) (by simp; omega)
  rw [Annulus.Auxiliary.append] at hh
  exact hh

end Curvature.Initial.Cap.Outer
