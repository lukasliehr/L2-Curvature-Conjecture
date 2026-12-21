import Curvature.Einstein.Basic
import Curvature.Geometry.Time.Basic
import Curvature.Sobolev.SchwartzCoordinates

/-!
# The reduced wave equation and its Cauchy data

Definition 27.9. The derivative index is the first index of a first
jet. The real time coordinate is zero-indexed. Derivatives on a slab
are taken within that slab, allowing both included time faces.

See `st:einstein-a:cauchy-problem`.
-/

open Filter Module Set Matrix
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein

open Sobolev (axis)

abbrev X := Sobolev.Domain 4
abbrev Source := Sym 4 → FirstJet → Sym 4

def jetWithin (D : Set X) (g : X → Sym 4) (x : X) (i : Fin 4) : Sym 4 :=
  fderivWithin ℝ g D x (axis i)

def jet (g : X → Sym 4) (x : X) (i : Fin 4) : Sym 4 :=
  fderiv ℝ g x (axis i)

def waveWithin (D : Set X) (g : X → Sym 4) (x : X) (i j : Fin 4) : ℝ :=
  ∑ a, ∑ b, (g x).val⁻¹ a b *
    (fderivWithin ℝ (fun y => jetWithin D g y b) D x (axis a)).val i j

def wave (g : X → Sym 4) (x : X) (i j : Fin 4) : ℝ :=
  ∑ a, ∑ b, (g x).val⁻¹ a b *
    (fderiv ℝ (fun y => jet g y b) x (axis a)).val i j

def Equation (D : Set X) (Q : Source) (g : X → Sym 4) : Prop :=
  ∀ x ∈ D, ∀ i j, waveWithin D g x i j = (Q (g x) (jetWithin D g x)).val i j

def slab (J : Time.Domain) : Set X := {x | x 0 ∈ J.carrier}

def point (t : ℝ) (x : Sobolev.Domain 3) : X :=
  WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) t x.ofLp)

@[simp] theorem point_time (t : ℝ) (x : Sobolev.Domain 3) : point t x 0 = t := rfl
@[simp] theorem point_space (t : ℝ) (x : Sobolev.Domain 3) (i : Fin 3) :
    point t x i.succ = x i := by simp [point]

def spacePart (y : X) : Sobolev.Domain 3 := WithLp.toLp 2 (fun i => y i.succ)

@[simp] theorem spacePart_point (t : ℝ) (x : Sobolev.Domain 3) : spacePart (point t x) = x := by
  ext i
  simp [spacePart]

@[simp] theorem point_spacePart (y : X) : point (y 0) (spacePart y) = y := by
  ext i
  cases i using Fin.cases <;> simp [spacePart]

structure Solves (D : Set X) (Q : Source) (g : X → Sym 4) : Prop where
  smooth : ContDiffOn ℝ ∞ g D
  values : MapsTo g D regular
  equation : Equation D Q g

def HasData (D : Set X) (g : X → Sym 4) (g₀ g₁ : Sobolev.Domain 3 → Sym 4) : Prop :=
  ∀ x, point 0 x ∈ D → g (point 0 x) = g₀ x ∧ jetWithin D g (point 0 x) 0 = g₁ x

variable {D : Set X} {g : X → Sym 4} {x : X}

theorem jetWithin_eq (hx : x ∈ interior D) : jetWithin D g x = jet g x := by
  ext i
  rw [jetWithin,jet,fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]

theorem waveWithin_eq (hx : x ∈ interior D) (i j : Fin 4) :
    waveWithin D g x i j = wave g x i j := by
  have he (b) : (fun y => jetWithin D g y b) =ᶠ[𝓝 x] fun y => jet g y b :=
    (isOpen_interior.eventually_mem hx).mono fun _ hy => congrFun (jetWithin_eq hy) b
  simp only [waveWithin,wave,fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [(he b).fderiv_eq (𝕜 := ℝ)]

theorem equation_open (hD : IsOpen D) (Q : Source) :
    Equation D Q g ↔ ∀ x ∈ D, ∀ i j, wave g x i j = (Q (g x) (jet g x)).val i j := by
  unfold Equation
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  have hi : x ∈ interior D := hD.interior_eq.symm ▸ hx
  simp only [waveWithin_eq hi,jetWithin_eq hi]

theorem data_slab (J : Time.Domain) (h₀ : (0:ℝ) ∈ J.carrier)
    (g₀ g₁ : Sobolev.Domain 3 → Sym 4) :
    HasData (slab J) g g₀ g₁ ↔
      ∀ x, g (point 0 x) = g₀ x ∧ jetWithin (slab J) g (point 0 x) 0 = g₁ x := by
  simp [HasData,slab,h₀]

end Curvature.Einstein
