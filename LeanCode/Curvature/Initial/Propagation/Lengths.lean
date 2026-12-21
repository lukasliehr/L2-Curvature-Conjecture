import Curvature.Initial.Propagation.Fast

/-!
# Continuity and fourth-power tails of the five lengths

Apply the smooth calculus to squared lengths before taking a
square root. The eighth-power decay of each squared length
suffices, including where the original tensor vanishes.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology Real
noncomputable section

namespace Curvature.Initial.Propagation
open Parabolic
open Parabolic.Graph (Field Plane Label Ambient Φ)
open GraphExtension (U)
open GraphExtension.Decay (Fast)
open Continuity (frame length box)
open RicciCoordinates (form field)
open Sobolev (axis)
open GraphTail (tail)
set_option synthInstance.maxSize 1024

def Vanishes (b : ℝ) (F : Label → ℝ) := ∃ A : ℝ, GraphTail.Decay b F A

structure Controlled (b : ℝ) (F : Label → ℝ) : Prop where
  cont : ContinuousOn F (box b)
  fast : Fast b F 0

variable {b c : ℝ} {g k : Field} {f : Label → ℝ} {F : Label → ℝ}

theorem Controlled.sum {G : Fin 3 → Label → ℝ} (h : ∀ i, Controlled b (G i)) :
    Controlled b (fun w => ∑ i, G i w) := by
  refine ⟨continuousOn_finsetSum _ fun i _ => (h i).cont,?_⟩
  simpa only [Finset.sum_const_zero] using
    (Fast.sum Finset.univ (u := G) (a := fun _ => 0) fun i => (h i).fast)

theorem Controlled.sq (h : Controlled b F) : Controlled b (fun w => F w ^ 2) := by
  refine ⟨h.cont.pow 2,?_⟩
  simpa only [pow_two,zero_mul] using h.fast.mul h.fast

theorem Controlled.vanish (h : Controlled b F) : Vanishes b F := by
  obtain ⟨A,hA,hb⟩ := h.fast.base.global h.cont 4
  refine ⟨A,hA,h.cont,fun w hw => ?_⟩
  simpa only [Real.norm_eq_abs,Nat.cast_ofNat,tail] using hb w hw

theorem Controlled.root (h : Controlled b F) : Vanishes b (fun w => √(F w)) := by
  obtain ⟨A,hA,hb⟩ := h.fast.base.global h.cont 8
  refine ⟨√A,Real.sqrt_nonneg _,h.cont.sqrt,fun w hw => ?_⟩
  have he : Continuation.Weight.power (-((8:ℕ):ℝ)) w.2 = tail w.2 ^ 2 := by
    unfold tail Continuation.Weight.power
    rw [← Real.rpow_two,← Real.rpow_mul (Continuation.Weight.pos _).le]
    norm_num
  have ht := (le_abs_self _).trans (hb w hw)
  rw [he] at ht
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_sqrt ht).trans_eq (by
    rw [Real.sqrt_mul hA,Real.sqrt_sq (GraphTail.tail_pos _).le])

variable (h : GraphExtension.Chart g k b c f)
include h

theorem scalar {T : Ambient → ℝ} (hc : ContDiffOn ℝ ∞ T (U c f))
    (hf : Fast b (T ∘ Φ f) 0) : Controlled b (T ∘ Φ f) :=
  ⟨((hc.comp h.rising.smooth_Φ h.maps).continuousOn.mono h.subset),hf⟩

theorem squared {V : Ambient → Ambient} (hc : ContDiffOn ℝ ∞ V (U c f))
    (hf : Fast b (V ∘ Φ f) 0) :
    Controlled b (fun w => length (g (Φ f w)) (V (Φ f w)) ^ 2) := by
  have hs := ((h.smooth_form.clm_apply hc).clm_apply hc)
  have he := (h.ambient_metric_fast.clm_apply hf).clm_apply hf
  rw [map_zero] at he
  have hw (w : Label) : length (g (Φ f w)) (V (Φ f w)) ^ 2 =
      form (g (Φ f w)) (V (Φ f w)) (V (Φ f w)) := by
    rw [length,Real.sq_sqrt]
    by_cases hz : V (Φ f w) = 0
    · simp [hz]
    exact (Graph.form_positive (h.prepared.positive _) hz).le
  simp_rw [hw]
  exact scalar h (T := fun x => form (g x) (V x) (V x)) hs he

theorem gradient_vanish : Vanishes b (gradientSize c g f ∘ Φ f) := by
  have hc := grad_smooth h
  have hs := (h.smooth_form.clm_apply hc).clm_apply hc
  have hf := gradient_fast h
  have he := (h.ambient_metric_fast.clm_apply hf).clm_apply hf
  rw [map_zero] at he
  exact (scalar h (T := fun x => form (g x) (gradient c g f x) (gradient c g f x)) hs he).root

theorem tangent_control (i : Fin 3) : Controlled b (fun w => length (g (Φ f w))
    (tangent c g f (Φ f w) (frame (g (Φ f w)) i)) ^ 2) :=
  squared h (V := fun x => tangent c g f x (frame (g x) i)) (tangent_smooth h i) (tangent_fast h i)

theorem tangent_vanish : Vanishes b (tangentSize c g f ∘ Φ f) :=
  (Controlled.sum (G := fun i w => length (g (Φ f w))
    (tangent c g f (Φ f w) (frame (g (Φ f w)) i)) ^ 2)
      (tangent_control h)).root

theorem derivative_vanish : Vanishes b (derivativeSize c g f ∘ Φ f) := by
  let G := fun (i j l : Fin 3) (w : Label) => derivativeShape c g f (Φ f w)
    (frame (g (Φ f w)) i) (frame (g (Φ f w)) j) (frame (g (Φ f w)) l)
  have he (i j l) : Controlled b (G i j l) :=
    scalar h (derivative_smooth h i j l) (derivative_fast h i j l)
  have h₁ (i j) : Controlled b (fun w => ∑ l, G i j l w ^ 2) :=
    Controlled.sum (G := fun l w => G i j l w ^ 2) fun l => (he i j l).sq
  have h₂ (i) : Controlled b (fun w => ∑ j, ∑ l, G i j l w ^ 2) :=
    Controlled.sum (G := fun j w => ∑ l, G i j l w ^ 2) (h₁ i)
  exact (Controlled.sum (G := fun i w => ∑ j, ∑ l, G i j l w ^ 2) h₂).root

theorem lapse_vanish :
    Vanishes b (fun w => GraphExtension.lapse c g f (Φ f w) - 1) := by
  have hf := h.lapse_fast.sub (Fast.const 1)
  rw [sub_self] at hf
  exact (scalar h (h.smooth_lapse.sub (contDiffOn_const (c := (1:ℝ)))) hf).vanish

theorem gauss_vanish : Vanishes b (GraphExtension.gauss c g f ∘ Φ f) :=
  (scalar h h.smooth_gauss h.gauss_fast).vanish

end Curvature.Initial.Propagation
