import Curvature.Initial.GraphExtension.Decay.Tail

/-!
# Smooth operations on rapidly convergent jets

A leading derivative of a composition is the smooth evaluation
of the differential on the original input and its directional
derivative. Induction therefore uses only the calculus of a pair
of jets. The ambient limit need only belong to the smooth locus.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.GraphExtension.Decay
open Parabolic.Graph (Label Plane)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (box)
open Sobolev (directional)

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : Label → V} {x : V} {g : Label → F} {y : F} {b : ℝ} {n : ℕ}

def d (v : Label) (f : Label → V) (w : Label) := fderiv ℝ f w v

def Level (b : ℝ) (f : Label → V) (x : V) : ℕ → Prop
  | 0 => Base b f x
  | n+1 => Base b f x ∧ ∀ v, Level b (d v f) 0 n

namespace Level

theorem base (h : Level b f x n) : Base b f x := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem lower (h : Level b f x (n+1)) : Level b f x n := by
  induction n generalizing f x with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1,fun v => ih (h.2 v)⟩

theorem congr (h : Level b f x n) (he : Tail b (fun w => f' =ᶠ[𝓝 w] f)) :
    Level b f' x n := by
  induction n generalizing f f' x with
  | zero => exact h.base.congr he
  | succ n ih =>
    refine ⟨h.base.congr he,fun v => ih (h.2 v) ?_⟩
    exact he.mono fun _ hw => (hw.fderiv (𝕜 := ℝ)).mono fun _ e => DFunLike.congr_fun e v

theorem pair (h : Level b f x n) (k : Level b g y n) :
    Level b (fun w => (f w,g w)) (x,y) n := by
  induction n generalizing f g x y with
  | zero => exact h.base.pair k.base
  | succ n ih =>
    refine ⟨h.base.pair k.base,fun v => (ih (h.2 v) (k.2 v)).congr ?_⟩
    refine (h.base.smooth.and k.base.smooth).mono fun w hw => ?_
    filter_upwards [hw.1.eventually (by simp),hw.2.eventually (by simp)] with z hz hz'
    exact DFunLike.congr_fun (((hz.differentiableAt one_ne_zero).hasFDerivAt.prodMk
      (hz'.differentiableAt one_ne_zero).hasFDerivAt).fderiv) v

theorem map (h : Level b f x n) {φ : V → F} (hφ : ContDiffAt ℝ ∞ φ x) :
    Level b (φ ∘ f) (φ x) n := by
  induction n generalizing V with
  | zero => exact h.base.map (hφ.of_le (by simp))
  | succ n ih =>
    have h₁ : ContDiffAt ℝ 1 φ x := hφ.of_le (by simp)
    refine ⟨h.base.map h₁,fun v => ?_⟩
    let ψ (z : V × V) := fderiv ℝ φ z.1 z.2
    have hψ : ContDiffAt ℝ ∞ ψ (x,0) :=
      ((hφ.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).comp _ contDiffAt_fst).clm_apply
        contDiffAt_snd
    have he := ih (h.lower.pair (h.2 v)) hψ
    rw [show ψ (x,0) = 0 from map_zero _] at he
    refine he.congr ((h.base.smooth.and (h.base.near
      (h₁.eventually (by simp)))).mono fun w hw => ?_)
    filter_upwards [hw.1.eventually (by simp),hw.1.continuousAt.eventually
      ((show ContDiffAt ℝ 1 φ (f w) from hw.2).eventually (by simp))] with z hz hz'
    exact DFunLike.congr_fun (((hz'.differentiableAt one_ne_zero).hasFDerivAt.comp z
      (hz.differentiableAt one_ne_zero).hasFDerivAt).fderiv) v

end Level

def Fast (b : ℝ) (f : Label → V) (x : V) := ∀ n, Level b f x n

namespace Fast

theorem base (h : Fast b f x) : Base b f x := h 0

theorem congr (h : Fast b f x) (he : Tail b (fun w => f' =ᶠ[𝓝 w] f)) :
    Fast b f' x := fun n => (h n).congr he

theorem pair (h : Fast b f x) (k : Fast b g y) :
    Fast b (fun w => (f w,g w)) (x,y) := fun n => (h n).pair (k n)

theorem map (h : Fast b f x) {φ : V → F} (hφ : ContDiffAt ℝ ∞ φ x) :
    Fast b (φ ∘ f) (φ x) := fun n => (h n).map hφ

theorem deriv (h : Fast b f x) (v : Label) : Fast b (d v f) 0 :=
  fun n => (h (n+1)).2 v

theorem const (x : V) : Fast b (fun _ => x) x := by
  have hb (a : V) : Base b (fun _ => a) a :=
    ⟨Tail.on_box fun _ _ => contDiffAt_const,fun m =>
      ⟨0,le_rfl,Tail.on_box fun _ _ => by simp⟩⟩
  intro n
  induction n generalizing x with
  | zero => exact hb x
  | succ n ih =>
    refine ⟨hb _,fun v => ?_⟩
    rw [show d v (fun _ => x) = fun _ => 0 by funext w; simp [d]]
    exact ih 0

theorem direction (h : Fast b f 0) (l : List Label) : Fast b (directional l f) 0 := by
  induction l with
  | nil => exact h
  | cons v l ih => exact ih.deriv v

end Fast
end Curvature.Initial.GraphExtension.Decay
