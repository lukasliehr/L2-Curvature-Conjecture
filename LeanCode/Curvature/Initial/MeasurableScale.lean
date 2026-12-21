import Curvature.Initial.MeasurableScale.Extension
import Curvature.Initial.MeasurableScale.Primitive

/-!
# Smooth integer Sobolev paths from decay of all mixed jets

Lemma `st:fm061-1:measurable-scale`. Every ordered jet has the
product L² bound and a uniform pointwise bound. The path in either
Fourier realization is smooth with the actual one-sided time jets
and a uniform bound for each of its time derivatives. The order and
the word are arbitrary, including zero and the empty word.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology
noncomputable section

namespace Curvature.Initial.MeasurableScale
open Parabolic.Graph (Label Plane)
open Continuity (times box)
open Sobolev (L2Class Hs)

variable {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {r : ℝ} {p : Label → E}

structure Slices [NormedSpace ℝ E] (r : ℝ) (p : Label → E) (l : Word)
    (P : V →L[ℝ] L2Class 2 E) (u : ℝ → V) : Prop where
  smooth : ContDiffOn ℝ ∞ u (times r)
  values : ∀ t ∈ times r, ⇑(P (u t)) =ᵐ[volume] fun y => jet r p l (t,y)
  bounded : ∃ B : ℝ, ∀ t ∈ times r, ‖u t‖ ≤ B
  derivatives : ∀ (n : ℕ) (t : ℝ), t ∈ times r →
    ⇑(P (iteratedDerivWithin n u (times r) t)) =ᵐ[volume]
      (fun y => iteratedDerivWithin n (fun s => jet r p l (s,y)) (times r) t)
  derivative_bounds : ∀ n : ℕ,
    ∃ B : ℝ, ∀ t ∈ times r, ‖iteratedDerivWithin n u (times r) t‖ ≤ B

theorem Model.slices [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace V] {m : ℕ}
    (M : Model E V m) (h : Data r p) (l : Word) :
    Slices r p l M.phys (M.path h l) :=
  ⟨M.smooth h l,fun _ ht => M.represents h l ht,
    isCompact_Icc.exists_bound_of_continuousOn (M.continuous h l),
    fun n _ ht => M.iterated h l n ht,M.bounded h l⟩

theorem Slices.zero [NormedSpace ℝ E] {l : Word} {P : V →L[ℝ] L2Class 2 E} {u : ℝ → V}
    (hu : Slices r p l P u) (hP : Function.Injective P)
    {t : ℝ} (ht : t ∈ times r) (hz : ∀ y, jet r p l (t,y) = 0) : u t = 0 := by
  apply hP
  rw [map_zero]
  apply Lp.ext
  filter_upwards [hu.values t ht,Lp.coeFn_zero E 2 volume] with y hy h0
  exact hy.trans ((hz y).trans h0.symm)

section Real
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def realModel (m : ℕ) : Model E (Hs.realSpace (m:ℝ) 2 E) m where
  phys := Hs.realPhysical (Nat.cast_nonneg m)
  injective := Hs.realPhysical_injective _
  contains u hu := (Hs.mem_real_integer_iff m u).mpr hu
  bound u v hv := by
    simpa only [Nat.cast_ofNat,show (2:ℝ)+1 = 3 by norm_num] using!
      (Hs.real_integer_norm_bounds (u := u) (g := v) hv).2

theorem Data.real (h : Data r p) (l : Word) (m : ℕ) :
    ∃ u : ℝ → Hs.realSpace (m:ℝ) 2 E, Slices r p l (Hs.realPhysical (Nat.cast_nonneg m)) u := by
  letI := FiniteDimensional.complete ℝ E
  exact ⟨_,(realModel m).slices h l⟩

end Real

section Complex
variable [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
attribute [local instance 50] InnerProductSpace.complexToReal
local instance complete : CompleteSpace E := FiniteDimensional.complete ℂ E

def complexModel (m : ℕ) : Model E (Hs (m:ℝ) 2 E) m where
  phys := (Hs.physical (Nat.cast_nonneg m)).restrictScalars ℝ
  injective := Hs.physical_injective _
  contains u hu := (Hs.mem_integer_iff m u).mpr hu
  bound u v hv := by
    simpa only [Nat.cast_ofNat,show (2:ℝ)+1 = 3 by norm_num] using!
      (Hs.integer_norm_bounds (u := u) (g := v) hv).2

theorem Data.complex (h : Data r p) (l : Word) (m : ℕ) :
    ∃ u : ℝ → Hs (m:ℝ) 2 E,
      Slices r p l ((Hs.physical (Nat.cast_nonneg m)).restrictScalars ℝ) u := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  exact ⟨_,(complexModel m).slices h l⟩

end Complex
end Curvature.Initial.MeasurableScale
