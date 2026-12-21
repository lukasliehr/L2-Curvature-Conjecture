import Curvature.Parabolic.Interior.Basic
import Curvature.Parabolic.Interior.Mixed.Product

/-!
# Differentiating the linear interior equation

Lemma `st:fd023-1:local-mixed`. The hypotheses on the coefficients
and source are imposed only through the specified finite order n.
Derivatives of the equation are taken in an open neighbourhood, so
the resulting identities also hold at the top time.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Interior.Mixed
open Graph (Plane)
open Sobolev (axis)

abbrev MatrixField := Event → RicciCoordinates.Mat 2

def principal (A : MatrixField) (u : Event → ℝ) (x : Event) :=
  ∑ i, ∑ j, A x i j * D (D u) x i j

def drift (V : Event → Plane) (u : Event → ℝ) (x : Event) :=
  ∑ i, V x i * D u x i

structure Problem (R M B : ℝ) (n : ℕ) where
  z : Event
  η : ℝ
  pos : 0 < η
  small : η ≤ 1
  u : Event → ℝ
  A : MatrixField
  V : Event → Plane
  c : Event → ℝ
  F : Event → ℝ
  Ω : Set Event
  opened : IsOpen Ω
  inside : Q z R ⊆ Ω
  state : ContDiffOn ℝ ∞ u Ω
  matrix : ContDiffOn ℝ ∞ A Ω
  vector : ContDiffOn ℝ ∞ V Ω
  scalar : ContDiffOn ℝ ∞ c Ω
  source : ContDiffOn ℝ ∞ F Ω
  equation : ∀ x ∈ Ω, dt u x = principal A u x + drift V u x + c x * u x + F x
  elliptic : ∀ x ∈ Q z R, Elliptic (A x)
  value : ∀ x ∈ Q z R, |u x| ≤ M * η
  control : ∀ l : Word, l.length ≤ n → ∀ x ∈ Q z R,
    (∀ i j, |jet l (fun y => A y i j) x| ≤ B) ∧ (∀ i, |jet l (fun y => V y i) x| ≤ B) ∧
    |jet l c x| ≤ B ∧ |jet l F x| ≤ B * η

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set Event} {x : Event} {u : Event → E}

theorem first_eq (ho : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω) (hx : x ∈ Ω) (i : Fin 2) :
    D u x i = jet [some i] u x :=
  D_eq ((hu.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)) i

theorem second_eq (ho : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω) (hx : x ∈ Ω) (i j : Fin 2) :
    D (D u) x i j = jet [some i,some j] u x := by
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) j
  have hd := ((D_smooth ho hu).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have he : L ∘ D u =ᶠ[𝓝 x] jet [some j] u :=
    (ho.eventually_mem hx).mono fun _ hy => first_eq ho hu hy j
  rw [D_eq hd]
  exact (DFunLike.congr_fun (L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv.symm
    (0,axis i)).trans (DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) _)

namespace Problem
variable {R M B : ℝ} {n : ℕ} (p : Problem R M B n)

def a (i j : Fin 2) (x : Event) := p.A x i j
def b (i : Fin 2) (x : Event) := p.V x i

def second (i j : Fin 2) (x : Event) := p.a i j x * jet [some i,some j] p.u x
def first (i : Fin 2) (x : Event) := p.b i x * jet [some i] p.u x

theorem a_smooth (i j) : ContDiffOn ℝ ∞ (p.a i j) p.Ω :=
  (RicciCoordinates.coord i j).contDiff.comp_contDiffOn p.matrix

theorem b_smooth (i) : ContDiffOn ℝ ∞ (p.b i) p.Ω :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn p.vector

theorem second_smooth (i j) : ContDiffOn ℝ ∞ (p.second i j) p.Ω :=
  (p.a_smooth i j).mul (smooth p.opened p.state _)

theorem first_smooth (i) : ContDiffOn ℝ ∞ (p.first i) p.Ω :=
  (p.b_smooth i).mul (smooth p.opened p.state _)

theorem expanded : EqOn (jet [none] p.u) (fun x =>
    (∑ i, ∑ j, p.second i j x) + (∑ i, p.first i x) + p.c x * p.u x + p.F x) p.Ω := by
  intro x hx
  refine (p.equation x hx).trans ?_
  simp only [principal,drift,second,first,a,b,second_eq p.opened p.state hx,
    first_eq p.opened p.state hx]

theorem differentiated (l : Word) (hx : x ∈ p.Ω) :
    jet (none::l) p.u x =
      (∑ i, ∑ j, jet l (p.second i j) x) + (∑ i, jet l (p.first i) x) +
        jet l (fun y => p.c y * p.u y) x + jet l p.F x := by
  have hs (i) : ContDiffOn ℝ ∞ (fun x => ∑ j, p.second i j x) p.Ω :=
    ContDiffOn.sum fun j _ => p.second_smooth i j
  have hs' : ContDiffOn ℝ ∞ (fun x => ∑ i, ∑ j, p.second i j x) p.Ω :=
    ContDiffOn.sum fun i _ => hs i
  have hf : ContDiffOn ℝ ∞ (fun x => ∑ i, p.first i x) p.Ω :=
    ContDiffOn.sum fun i _ => p.first_smooth i
  have hc := p.scalar.mul p.state
  change jet [none] (jet l p.u) x = _
  rw [commute p.opened p.state [none] l hx,congr p.opened p.expanded l hx]
  simp only [add p.opened ((hs'.add hf).add hc) p.source l hx,
    add p.opened (hs'.add hf) hc l hx,add p.opened hs' hf l hx,
    sum (fun i y => ∑ j, p.second i j y) p.opened hs l hx,
    sum p.first p.opened p.first_smooth l hx,fun i => sum (p.second i) p.opened (p.second_smooth i) l hx]

end Problem
end Curvature.Parabolic.Interior.Mixed
