import Curvature.Initial.AngularDecay.Tail

/-!
# Smooth operations on differences of joint angular jets

Induct on the number of ordered differentiations. The comparison
curve on the right depends only on the angle. Differentiation in
a physical direction therefore kills the entire reference term.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.AngularDecay
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box)
open ForcedStrip (Phase Direction S2 Regular JointRegular AmbientTensor)
open Sobolev (axis)
open RicciCoordinates (Mat form field)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {f f' : Space → V} {a a' : ℝ → V} {u : Space → E} {b : ℝ → E} {n : ℕ}

def diff (v : Space) (f : Space → V) (x : Space) := fderiv ℝ f x v
def refDiff (v : Space) (a : ℝ → V) (t : ℝ) := fderiv ℝ a t v.1

def Level (f : Space → V) (a : ℝ → V) : ℕ → Prop
  | 0 => Base f a
  | n+1 => Base f a ∧ ∀ v, Level (diff v f) (refDiff v a) n

namespace Level

theorem base (h : Level f a n) : Base f a := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem lower (h : Level f a (n+1)) : Level f a n := by
  induction n generalizing f a with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1,fun v => ih (h.2 v)⟩

theorem congr (h : Level f a n) (he : Tail (fun z => f' =ᶠ[𝓝 (atZero z)] f))
    (ha : a' =ᶠ[𝓝 0] a) : Level f' a' n := by
  induction n generalizing f f' a a' with
  | zero => exact h.base.congr he ha
  | succ n ih =>
    refine ⟨h.base.congr he ha,fun v => ih (h.2 v) ?_ ?_⟩
    · exact he.mono fun _ hw => (hw.fderiv (𝕜 := ℝ)).mono fun _ e => DFunLike.congr_fun e v
    exact (ha.fderiv (𝕜 := ℝ)).mono fun _ e => DFunLike.congr_fun e v.1

theorem pair (h : Level f a n) (k : Level u b n) :
    Level (fun p => (f p,u p)) (fun t => (a t,b t)) n := by
  induction n generalizing f u a b with
  | zero => exact h.base.pair k.base
  | succ n ih =>
    refine ⟨h.base.pair k.base,fun v => (ih (h.2 v) (k.2 v)).congr ?_ ?_⟩
    · refine (h.base.smooth.and k.base.smooth).mono fun w hw => ?_
      filter_upwards [hw.1.eventually (by simp),hw.2.eventually (by simp)] with z hz hz'
      exact DFunLike.congr_fun (((hz.differentiableAt one_ne_zero).hasFDerivAt.prodMk
        (hz'.differentiableAt one_ne_zero).hasFDerivAt).fderiv) v
    filter_upwards [(h.base.ref.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp),
      (k.base.ref.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)] with t ht ht'
    exact DFunLike.congr_fun (((ht.differentiableAt one_ne_zero).hasFDerivAt.prodMk
      (ht'.differentiableAt one_ne_zero).hasFDerivAt).fderiv) v.1

theorem map (h : Level f a n) {φ : V → E} (hφ : ContDiffAt ℝ ∞ φ (a 0)) :
    Level (φ ∘ f) (φ ∘ a) n := by
  induction n generalizing V with
  | zero => exact h.base.map hφ
  | succ n ih =>
    have h₁ : ContDiffAt ℝ 1 φ (a 0) := hφ.of_le (by simp)
    refine ⟨h.base.map hφ,fun v => ?_⟩
    let ψ (z : V × V) := fderiv ℝ φ z.1 z.2
    have hψ : ContDiffAt ℝ ∞ ψ (a 0,refDiff v a 0) :=
      ((hφ.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).comp (f := Prod.fst) (a 0,refDiff v a 0) contDiffAt_fst).clm_apply
        contDiffAt_snd
    refine (ih (h.lower.pair (h.2 v)) hψ).congr ?_ ?_
    · refine ((h.base.smooth.and (h.base.near
        (h₁.eventually (by simp)))).mono fun w hw => ?_)
      filter_upwards [hw.1.eventually (by simp),hw.1.continuousAt.eventually
        ((show ContDiffAt ℝ 1 φ (f (atZero w)) from hw.2).eventually (by simp))] with z hz hz'
      exact DFunLike.congr_fun (((hz'.differentiableAt one_ne_zero).hasFDerivAt.comp z
        (hz.differentiableAt one_ne_zero).hasFDerivAt).fderiv) v
    filter_upwards [(h.base.ref.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp),
      h.base.ref.continuousAt.eventually (h₁.eventually (by simp))] with t ht ht'
    exact DFunLike.congr_fun (((ht'.differentiableAt one_ne_zero).hasFDerivAt.comp t
      (ht.differentiableAt one_ne_zero).hasFDerivAt).fderiv) v.1

end Level

def Fast (f : Space → V) (a : ℝ → V) := ∀ n, Level f a n

namespace Fast

theorem base (h : Fast f a) : Base f a := h 0

theorem congr (h : Fast f a) (he : Tail (fun z => f' =ᶠ[𝓝 (atZero z)] f))
    (ha : a' =ᶠ[𝓝 0] a) : Fast f' a' := fun n => (h n).congr he ha

theorem left (h : Fast f a) (he : Tail (fun z => f' =ᶠ[𝓝 (atZero z)] f)) :
    Fast f' a := h.congr he .rfl

theorem right (h : Fast f a) (ha : a' =ᶠ[𝓝 0] a) :
    Fast f a' := h.congr (Tail.all fun _ _ => .rfl) ha

theorem pair (h : Fast f a) (k : Fast u b) :
    Fast (fun p => (f p,u p)) (fun t => (a t,b t)) := fun n => (h n).pair (k n)

theorem map (h : Fast f a) {φ : V → E} (hφ : ContDiffAt ℝ ∞ φ (a 0)) :
    Fast (φ ∘ f) (φ ∘ a) := fun n => (h n).map hφ

theorem deriv (h : Fast f a) (v : Space) : Fast (diff v f) (refDiff v a) :=
  fun n => (h (n+1)).2 v

theorem curve (ha : ContDiffAt ℝ ∞ a 0) : Fast (fun p => a p.1) a := by
  intro n
  have hb (a : ℝ → V) (ha : ContDiffAt ℝ ∞ a 0) : Base (fun p => a p.1) a :=
    ⟨Tail.all fun z _ => (ha.comp (f := Prod.fst) (atZero z) contDiffAt_fst).of_le (by simp),ha,fun m =>
      ⟨0,le_rfl,Tail.all fun _ _ => by simp [atZero]⟩⟩
  induction n generalizing a with
  | zero => exact hb a ha
  | succ n ih =>
    refine ⟨hb a ha,fun v => ?_⟩
    have hv : ContDiffAt ℝ ∞ (refDiff v a) 0 :=
      (ha.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffAt_const
    refine (ih hv).congr (Tail.all fun z _ => ?_) .rfl
    filter_upwards [(show ContinuousAt (fun p : Space => p.1) (atZero z) from continuous_fst.continuousAt).eventually
      ((ha.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp))] with p hp
    exact DFunLike.congr_fun (((hp.differentiableAt one_ne_zero).hasFDerivAt.comp p
      hasFDerivAt_fst).fderiv) v

theorem const (x : V) : Fast (fun _ => x) (fun _ => x) := curve contDiffAt_const

end Fast
end Curvature.Initial.AngularDecay
