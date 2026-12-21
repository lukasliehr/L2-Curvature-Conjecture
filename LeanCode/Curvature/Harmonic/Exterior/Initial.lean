import Curvature.Harmonic.Exterior.Annulus

/-!
# Scalar control at the starting order

For Proposition 17.68 every ordered word is one component of a
classical array. Arbitrary restriction to an exterior subset and
projection onto a component are both contractive.

See `st:a3-harmonic-order:coordinates`.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart

open Weighted (Region vol exterior StringIndex directions)
open Sobolev (directional axis)
open Sobolev.Morrey (supSize)
open Extension.Ball.Density (D₁)
open LimitNotation (classicalArray cSize)
open Calculus.ProductDerivative (Field)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Region} {f : X → E} {x : X} {R T D : ℝ} {q j : ℕ}

open Calculus.ProductDerivative (ordered Word)

theorem word_bound [CompleteSpace E] {ι : Type*} [Fintype ι]
    (hs : ContDiffOn ℝ ∞ f Ω) (L : ι → E →L[ℝ] ℝ)
    (hl : ∀ z, ‖z‖ ^ 2 = ∑ i, ‖L i z‖ ^ 2) (i : ι) (I : Word) (hi : I.length ≤ q) :
    eLpNorm (ordered I (L i ∘ f)) 2 (vol Ω) ≤ hnorm Ω q f := by
  have hh := ordered_le_hnorm f Ω hi
  rw [eLpNorm_congr_ae (ordered_classical hs I.length)] at hh
  refine le_trans (eLpNorm_mono_ae ?_) hh
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  have he : ordered I (L i ∘ f) x = L i (classicalArray I.length f x I.get) := by
    have hc := directional_proj hs (L i) (I.map axis) hx
    change _ = L i (directional (directions I.get) f x)
    rw [directions,List.ofFn_get]
    exact hc
  rw [he]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [LimitNotation.classicalArray_sq]
  have hu := Finset.single_le_sum (f := fun σ : StringIndex I.length =>
    ‖directional (directions σ) f x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ I.get)
  refine le_trans ?_ hu
  rw [hl]
  exact Finset.single_le_sum (f := fun i => ‖L i (classicalArray I.length f x I.get)‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem initial_control {G J : Field} {s r D : ℝ} (hs : s ≤ r)
    (hG : ContDiffOn ℝ ∞ G (exterior s)) (hJ : ContDiffOn ℝ ∞ J (exterior s))
    (hb : hnorm (exterior s) 1 (D₁ G) + hnorm (exterior s) 1 J ≤ ENNReal.ofReal D) :
    Control G J 1 r D := by
  have hm : vol (exterior r) ≤ vol (exterior s) :=
    Measure.restrict_mono_set _ fun _ hx => lt_of_le_of_lt hs hx
  intro c I hI
  refine (eLpNorm_mono_measure _ hm).trans (le_trans ?_ hb)
  cases c with
  | metric i a b =>
    exact le_add_right (word_bound (first_smooth hG) Tail.proj Tail.first_sq (i,a,b) I hI)
  | second a b =>
    exact le_add_left (word_bound hJ (fun p : Tail.P => RicciCoordinates.coord p.1 p.2)
      Tail.matrix_sq (a,b) I hI)

end Curvature.Harmonic.ExteriorChart
