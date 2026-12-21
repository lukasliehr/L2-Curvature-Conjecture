import Curvature.Parabolic.Continuation.Ordered
import Curvature.Parabolic.Composition.Array.Projection
import Curvature.Parabolic.Fourier.Partial

/-!
# Scalar entries of the ordered derivatives of the slope

For `st:strip:slope-product`, retain the order of every word until
the final sum. Up to order six on the slope, each scalar entry has
two spare Sobolev orders and hence a bounded continuous realization.
-/

open Filter MeasureTheory Set
open scoped ContDiff Real Topology InnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Continuation.SlopeProduct
open Graph (Plane)
open Sobolev (Hs axis directional classicalGradient symbol multiplicity)
open Ordered (directions Word)
local notation "rep" => Hs.realRepresentative
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {r : Plane → ℝ} {u : H 9} {j : ℕ}

private theorem append_axis (l : List Plane) (i : Fin 2) (r : Plane → ℝ) :
    directional (l ++ [axis i]) r =
      directional l (fun y => classicalGradient r y i) := by
  induction l with
  | nil => rfl
  | cons v l ih => simp only [List.cons_append,directional,ih]

theorem component (hr : ContDiff ℝ ∞ r) (a : Word j) (i : Fin 2) :
    (fun x => directional (directions a) (classicalGradient r) x i) =
      directional (directions a ++ [axis i]) r := by
  rw [append_axis]
  exact (Composition.word_linear (Ordered.gradient_smooth hr)
    (EuclideanSpace.proj i) (directions a)).symm

def entry (a : Word j) (i : Fin 2) (r : Plane → ℝ) (x : Plane) :=
  directional (directions a) (classicalGradient r) x i

def sym (a : Word j) (i : Fin 2) (ξ : Plane) := symbol (directions a ++ [axis i]) ξ

theorem realization (hr : ContDiff ℝ ∞ r) (hu : ∀ x, rep u x = r x) (hj : j ≤ 6)
    (a : Word j) (i : Fin 2) :
    ∃ v : H 2, (rep v = entry a i r) ∧
      v.val.frequency =ᵐ[volume] fun ξ => sym a i ξ • u.val.frequency ξ := by
  let l := List.ofFn a ++ [i]
  have he : l.map axis = directions a ++ [axis i] := by simp [l,directions]
  have hp := Sobolev.coordinateDirections_perm l
  rw [he] at hp
  have hn := hp.length_eq
  rw [Sobolev.coordinateDirections_length] at hn
  have hn' : (∑ k, multiplicity l k) = j+1 := by simpa [directions] using hn.symm
  have hb : (2:ℝ) + ((∑ k, multiplicity l k : ℕ) : ℝ) ≤ 9 := by
    rw [hn']
    norm_cast
    omega
  refine ⟨realPartialOf 2 9 (multiplicity l) ℝ hb u,?_,?_⟩
  · have hd : ContDiffOn ℝ (j+1 : ℕ) r univ :=
      (hr.of_le (by exact_mod_cast (le_top : ((j+1 : ℕ) : ℕ∞) ≤ ⊤))).contDiffOn
    rw [realPartialOf_value (by norm_num),show rep u = r from funext hu]
    exact (funext fun x => Sobolev.directional_perm isOpen_univ hd
      (by simp [directions]) hp (mem_univ x)).symm.trans (component hr a i).symm
  · refine (realPartialOf_frequency _ hb u).trans (.of_forall fun ξ => ?_)
    have hs : sym a i ξ = symbol (Sobolev.coordinateDirections (multiplicity l)) ξ :=
      (hp.map (fun v => 2 * π * Complex.I * Complex.ofReal (inner ℝ ξ v))).prod_eq
    dsimp only
    rw [Hs.derivativeFrequency,hs,Sobolev.symbol_coordinates]

end Curvature.Parabolic.Continuation.SlopeProduct
