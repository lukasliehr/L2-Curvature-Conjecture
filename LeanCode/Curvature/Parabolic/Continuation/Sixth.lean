import Curvature.Parabolic.Continuation.Sixth.Prefix
import Curvature.Parabolic.Continuation.ForcingFive

/-!
# Uniform sixth order control from the slope

Theorem 21.12 (`sc:paracont:continuation`). On each closed prefix
the actual graph gives the velocity in H⁶ and the forcing in H⁵.
The same numerical smallness absorbs the H⁷ term for all prefixes.
The final bound needs no regularity or trace at the omitted endpoint.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Continuation.Sixth
open Sobolev (Hs directional axis classicalGradient)
open Graph (Plane Field slope strip deviation size)
open Threshold (Lstar ε)
open ForcingFive (F constant sixth seventh)
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

section Prefix

variable {a b L R D M lo hi t : ℝ} {S : WithTop ℝ} {g k : Field}
    (h : Data R lo hi g k) (hg : deviation g ≤ ε)
    (hd : R ≤ D) (hm : size 6 g k ≤ M)
    (u : Solution g k a S)
    (hp : ∀ w ∈ strip (domain a S), ‖slope u.f w‖ ≤ ε)

include h in
theorem smooth_forcing {r : Plane → ℝ} (hr : ContDiff ℝ ∞ r) (s : ℝ) :
    ContDiff ℝ ∞ (F g k s r) := by
  rw [ForcingFive.forcing_eq,← ForcingFive.Expansion.evaluate_initial]
  exact ForcingFive.Expansion.evaluate_smooth (ForcingFive.fields_smooth h) s hr _

include h hg hd hm hp

theorem strings (ht : t ∈ domain a S) (l : List (Fin 2)) (hl : l.length ≤ 5) :
    (eLpNorm (directional (l.map axis) (F g k t (slice u t))) 2 volume).toReal ≤
      Lstar * ε * ‖u.path.order 7 t‖ + constant D M * (1 + ‖mid (u.path.order 7 t)‖) := by
  have he : ∀ x, Hs.realRepresentative (u.path.order 9 t) x = slice u t x :=
    fun x => congrFun (u.path.remainder_eq (by decide : 2 ≤ 9) ht).symm x
  have hs : ∀ x, ‖classicalGradient (slice u t) x‖ ≤ ε := by
    intro x
    rw [slope_eq u ht]
    exact hp (t,x) ⟨ht,mem_univ _⟩
  have hb := (ForcingFive.estimate h hg Threshold.positive.le
    (Threshold.small.trans (min_le_right _ _)) hd hm (slice_smooth u ht) he hs t l hl).2
  have h₇ := u.path.lower (by decide : 7 ≤ 9) ht
  have h₆ := u.path.lower (by decide : 6 ≤ 9) ht
  have hmid := u.path.lower (by decide : 6 ≤ 7) ht
  unfold seventh sixth at hb
  unfold mid
  erw [h₇,h₆,← hmid] at hb
  exact hb

/-- The dissipative estimate holds through both faces. -/
theorem differential_bound (hab : a < b) (hb : Icc a b ⊆ domain a S) (ht : t ∈ Icc a b)
    {v : H 6} (hv : HasDerivWithinAt (u.path.order 6) v (Icc a b) t) :
    2 * ⟪u.path.order 6 t,v⟫ + ‖u.path.order 7 t‖^2 ≤
      B D M * (1 + ‖u.path.order 6 t‖^2) :=
  differential_of_strings u (fun s hs => smooth_forcing h (slice_smooth u hs) s)
    (fun _ => strings h hg hd hm u hp) hab hb ht hv

theorem prefix_bound (hb : b ∈ domain a S) :
    1 + ‖u.path.order 6 b‖^2 ≤
      Real.exp (B D M * (b-a)) * (1 + ‖u.initial 6‖^2) :=
  growth_of_strings u (fun s hs => smooth_forcing h (slice_smooth u hs) s)
    (fun _ => strings h hg hd hm u hp) hb

theorem bound (hb : b ∈ domain a S) (hl : b-a ≤ L) :
    ‖u.path.order 6 b‖^2 ≤ C₆ L D M * (1 + ‖u.initial 6‖^2) :=
  uniform_bound hl (prefix_bound h hg hd hm u hp hb)

end Prefix

theorem continuation {a S L R D M lo hi : ℝ} {g k : Field} (h : Data R lo hi g k)
    (hg : deviation g ≤ ε) (hd : R ≤ D) (hm : size 6 g k ≤ M)
    (u : Solution g k a S) (hp : ∀ w ∈ strip (domain a S), ‖slope u.f w‖ ≤ ε)
    (hl : S-a ≤ L) :
    (⨆ t : domain a S, ‖u.path.order 6 t.val‖^2) ≤ C₆ L D M * (1 + ‖u.initial 6‖^2) := by
  letI : Nonempty (domain a S) := ⟨⟨a,u.start⟩⟩
  refine ciSup_le fun t => bound h hg hd hm u hp t.property ?_
  exact (sub_le_sub_right (WithTop.coe_lt_coe.mp t.property.2).le a).trans hl

end Curvature.Parabolic.Continuation.Sixth
