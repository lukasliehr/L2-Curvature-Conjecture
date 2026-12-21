import Curvature.Initial.NormalizedPrefix.Chart
import Curvature.Initial.Continuity.Transport

/-!
# Changing the horizontal basis of a fixed strip

For `st:PI-regx:forced-strip:theorem`, two orthogonal frames
with the same final column differ by an orthogonal horizontal
block. The equality of phases below is in the original axes.
-/

open Filter Metric Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Initial.Strip.Charts

open Parabolic
open Parabolic.Graph (Field Plane Ambient Label Φ vertical)
open Continuity (Incoming)
open Continuity.Rotation (block block_apply block_orthogonal horizontal)
open Continuity.Transport (transpose_left transpose_right column maximal_time)
open Local (rotate)
open Sobolev (axis)
local notation "op" => euclideanOperator

def phase (S : WithTop ℝ) (f : Label → ℝ) :=
  Continuity.Transport.extended (Continuation.domain (-2) S) f

def whole (S : WithTop ℝ) (f : Label → ℝ) :=
  Graph.image (Continuation.domain (-2) S) f ∪ {x | vertical x < -2}

def physical (Q : RicciCoordinates.Mat 3) (S : WithTop ℝ) (f : Label → ℝ) :=
  phase S f ∘ op Qᵀ

def physicalDomain (Q : RicciCoordinates.Mat 3) (S : WithTop ℝ) (f : Label → ℝ) :=
  op Qᵀ ⁻¹' whole S f

variable {Q R : RicciCoordinates.Mat 3} {P : RicciCoordinates.Mat 2}
    {g k : Field} {S T : WithTop ℝ}

theorem fix_axis (hQ : Qᵀ * Q = 1) (hu : op Q (axis 2) = axis 2) :
    ∃ P : RicciCoordinates.Mat 2, Pᵀ * P = 1 ∧ Q = block P := by
  let P := Q.submatrix (Fin.castSucc : Fin 2 → Fin 3) Fin.castSucc
  have hc (i : Fin 3) : Q i 2 = axis (2:Fin 3) i :=
    (column Q 2 i).symm.trans (congrArg (fun v : Ambient => v i) hu)
  have he : op Qᵀ (axis 2) = axis 2 := by
    exact (congrArg (op Qᵀ) hu.symm).trans (transpose_left hQ _)
  have hr (i : Fin 3) : Q 2 i = axis (2:Fin 3) i :=
    (column Qᵀ 2 i).symm.trans (congrArg (fun v : Ambient => v i) he)
  have heq : Q = block P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P,block,hr,hc,axis]
  refine ⟨P,?_,heq⟩
  rw [heq] at hQ
  ext i j
  have hh := congrArg (fun M : RicciCoordinates.Mat 3 => M i.castSucc j.castSucc) hQ
  fin_cases i <;> fin_cases j <;>
    simpa [block,Matrix.mul_apply,Fin.sum_univ_three,Fin.sum_univ_two] using hh

theorem relative (hQ : Qᵀ * Q = 1) (hR : Rᵀ * R = 1)
    (hu : op R (axis 2) = op Q (axis 2)) :
    ∃ P : RicciCoordinates.Mat 2, Pᵀ * P = 1 ∧ R = Q * block P := by
  have h₁ : (Qᵀ * R)ᵀ * (Qᵀ * R) = 1 := by
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc Q Qᵀ,
      mul_eq_one_comm.mp hQ,Matrix.one_mul,hR]
  have h₂ : op (Qᵀ * R) (axis 2) = axis 2 := by
    rw [euclideanOperator_mul,hu,transpose_left hQ]
  obtain ⟨P,hP,h⟩ := fix_axis h₁ h₂
  exact ⟨P,hP,by rw [← h,← Matrix.mul_assoc,mul_eq_one_comm.mp hQ,Matrix.one_mul]⟩

theorem axes (hQ : Qᵀ * Q = 1) : NormalizedPrefix.Axes Q := by
  let w : Angular.Sphere := ⟨op Q (axis 2),by simp [Local.norm_map hQ,axis]⟩
  obtain ⟨i,hi⟩ := Local.RotationCover.small.cover w
  have hh := Local.RotationCover.small.valid i w hi
  obtain ⟨P,hP,he⟩ := relative hh.1 hQ hh.2.2.symm
  rw [he]
  exact NormalizedPrefix.Axes.of_horizontal Local.RotationCover.small_extended hi hP

private theorem fixed {g' k' : Field} (hP : Pᵀ * P = 1) (hd : Local.Prepared 1 g k)
    (u : Incoming g k S) (v : Incoming g' k' T)
    (hg : g' = rotate (block P) g) (hk : k' = rotate (block P) k) :
    S = T ∧ (∀ x, x ∈ whole T v.solution.f ↔ op (block P) x ∈ whole S u.solution.f) ∧
    ∀ x ∈ whole T v.solution.f, phase T v.solution.f x = phase S u.solution.f (op (block P) x) := by
  subst g' k'
  have he := maximal_time hP hd u v
  subst T
  refine ⟨rfl,?_,Continuity.Transport.extended_eq hP hd u v Subset.rfl⟩
  intro x
  have hh : vertical (op (block P) x) = vertical x := by
    conv_lhs => rw [← Graph.point_split x,block_apply,Graph.vertical_point]
  rw [whole,whole,Continuity.Transport.image_eq hP hd u v Subset.rfl]
  simp only [mem_union,mem_preimage,mem_setOf,hh]

theorem overlap (hd : Local.Prepared 1 g k) (hQ : Qᵀ * Q = 1) (hR : Rᵀ * R = 1)
    (hu : op R (axis 2) = op Q (axis 2))
    (u : Incoming (rotate Q g) (rotate Q k) S)
    (v : Incoming (rotate R g) (rotate R k) T) :
    S = T ∧ physicalDomain R T v.solution.f = physicalDomain Q S u.solution.f ∧
    EqOn (physical R T v.solution.f) (physical Q S u.solution.f) (physicalDomain R T v.solution.f) := by
  obtain ⟨P,hP,he⟩ := relative hQ hR hu
  subst R
  have H := (horizontal hP hQ).2.2.2
  obtain ⟨ht,hi,hv⟩ := fixed hP (Continuity.Rotation.prepared hQ hd) u v (H _) (H _)
  have hm (x : Ambient) : op (block P) (op (Q * block P)ᵀ x) = op Qᵀ x := by
    rw [transpose_mul,euclideanOperator_mul,transpose_right (block_orthogonal hP)]
  exact ⟨ht,Set.ext fun x => (hi _).trans (by rw [hm]; rfl),
    fun x hx => (hv _ hx).trans (congrArg _ (hm x))⟩

end Curvature.Initial.Strip.Charts
