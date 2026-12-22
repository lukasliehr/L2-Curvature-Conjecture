import Curvature.Initial.ShellMixed.Restricted

/-!
# One estimate for all jets on each of the two smaller cylinders
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ShellMixed
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ strip)
open Parabolic.Interior (Event Q Elliptic)
open Parabolic.Interior.Mixed (Letter Word jet)
open Sobolev (directional axis)
open OverlapCylinder (ℓ ell_pos)
open Local.Rotation (Index)
open InverseJets (Target Slot space marked Restricted)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Parabolic.Interior.Mixed (MatrixField Inputs local_mixed principal drift)
open Parabolic.Interior (dt)
open ShellEquation (Ω opened)

def coefficient (A : MatrixField) (V : Event → Plane) (c : Event → ℝ)
    (l : Word) (x : Event) (B : ℝ) :=
  (∀ i j, |jet l (fun y => A y i j) x| ≤ B) ∧
  (∀ i, |jet l (fun y => V y i) x| ≤ B) ∧ |jet l c x| ≤ B

theorem coefficient.mono {A : MatrixField} {V : Event → Plane} {c : Event → ℝ}
    {l : Word} {x : Event} {B C : ℝ} (h : coefficient A V c l x B) (hB : B ≤ C) :
    coefficient A V c l x C :=
  ⟨fun i j => (h.1 i j).trans hB,fun i => (h.2.1 i).trans hB,h.2.2.trans hB⟩

def estimated (r : ℝ) (M : ℝ) (K : ℕ → ℝ) (n : ℕ) (B : ℝ) :=
  ∀ p : Inputs r M K (2*n), ∀ x ∈ Q p.z (r/2),
    ∀ l : Word, l.length ≤ n → |jet l p.u x| ≤ B*p.η

theorem exists_interior (r : ℝ) (hr : 0 < r) (M : ℝ) (K : ℕ → ℝ) (n : ℕ) :
    ∃ B, 0 < B ∧ estimated r M K n B := by
  obtain ⟨B,hB,he⟩ := local_mixed (half_pos hr) (half_lt_self hr) M K n
  exact ⟨B,hB,fun p x hx => (he p x hx).1⟩

def interiorCost (r : ℝ) (hr : 0 < r) (M : ℝ) (K : ℕ → ℝ) (n : ℕ) :=
  (exists_interior r hr M K n).choose

theorem interior_pos (r : ℝ) (hr : 0 < r) (M : ℝ) (K : ℕ → ℝ) (n : ℕ) :
    0 < interiorCost r hr M K n := (exists_interior r hr M K n).choose_spec.1

variable {M η r : ℝ} {K : ℕ → ℝ} {z : Event} {A : MatrixField} {V : Event → Plane}
    {u c F : Event → ℝ}

theorem estimate (hr : 0 < r) (hη : η ∈ Ioc 0 1) (hi : Q z r ⊆ Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) (hA : ContDiffOn ℝ ∞ A Ω)
    (hV : ContDiffOn ℝ ∞ V Ω) (hc : ContDiffOn ℝ ∞ c Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (he : ∀ x ∈ Ω, dt u x = principal A u x + drift V u x + c x * u x + F x)
    (hp : ∀ x ∈ Q z r, Elliptic (A x))
    (hv : ∀ x ∈ Q z r, |u x| ≤ M*η)
    (hk : ∀ l : Word, ∀ x ∈ Q z r, coefficient A V c l x (K l.length))
    (hb : ∀ l : Word, ∀ x ∈ Q z r, |jet l F x| ≤ K l.length * η) :
    ∀ l : Word, ∀ x ∈ Q z (r/2), |jet l u x| ≤ interiorCost r hr M K l.length * η := by
  intro l x hx
  let p : Inputs r M K (2*l.length) :=
    ⟨z,η,hη.1,hη.2,u,A,V,c,F,⟨Ω,opened,hi,hu,hA,hV,hc,hF,he⟩,hp,hv,
      fun m _ y hy => ⟨(hk m y hy).1,(hk m y hy).2.1,(hk m y hy).2.2,hb m y hy⟩⟩
  exact (exists_interior r hr M K l.length).choose_spec.2 p x hx l le_rfl

theorem half : 0 < ℓ/2 := half_pos ell_pos
theorem quarter : 0 < ℓ/4 := by norm_num [ℓ]

def firstCost (M : ℝ) (K : ℕ → ℝ) := interiorCost (ℓ/2) half M K

def secondCost (M : ℝ) (K L : ℕ → ℝ) :=
  interiorCost (ℓ/4) quarter M (fun n => max (K n) (L n))

theorem quarter_inside (z : Event) : Q z (ℓ/4) ⊆ Q z (ℓ/2) :=
  Parabolic.Interior.subset z quarter.le (by norm_num [ℓ])

theorem center (z : Event) (r : ℝ) (hr : 0 ≤ r) : z ∈ Q z r :=
  ⟨⟨sub_le_self _ (sq_nonneg _),le_rfl⟩,mem_closedBall_self hr⟩

end Curvature.Initial.ShellMixed
