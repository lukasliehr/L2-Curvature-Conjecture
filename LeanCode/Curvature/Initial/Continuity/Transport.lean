import Curvature.Initial.Continuity.Transport.Solution
import Curvature.Parabolic.Graph.Identities.Coordinates

/-!
# Horizontal orthogonal transport of the incoming graph

Lemma 53.30 (`st:fd067-2:transport`). Every restriction of the
graph image transforms by the same block matrix, and the formula
for inverse time includes the affine extension below the collar.
-/

open Filter MeasureTheory Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Continuity.Transport
open Parabolic
open Parabolic.Graph (Field Label Plane Ambient spatial slope hessian rhs Φ q X)
open Sobolev (Domain axis)
open RicciCoordinates (Mat form field grad)
open Rotation (block block_apply block_orthogonal)
open Local (rotate)
open Continuation (domain)
local notation "op" => euclideanOperator

variable {S T : WithTop ℝ} {g k : Field} {P : Mat 2} {J : Set ℝ}
    (hp : Pᵀ * P = 1) (h : Local.Prepared 1 g k)
    (u : Incoming g k S) (v : Incoming (rotate (block P) g) (rotate (block P) k) T)

private theorem phase_value (u : Incoming g k S) (hJ : J ⊆ domain (-2) S)
    {t : ℝ} (ht : t ∈ J) (y : Plane) :
    Graph.phase 0 J u.solution.f (Φ u.solution.f (t,y)) = t := by
  have hi : InjOn (Φ u.solution.f) (Graph.strip J) :=
    (u.solution.regular.time.injective (fun w hw => u.speed _ hw.1 _)).mono
      (prod_mono hJ Subset.rfl)
  have he : Graph.labels J u.solution.f (Φ u.solution.f (t,y)) = (t,y) :=
    hi.leftInvOn_invFunOn ⟨ht,mem_univ _⟩
  rw [Graph.phase,he,zero_add]

/-- The extension is used on the graph image and below the first
plane. Its value off those sets is immaterial. -/
def extended (J : Set ℝ) (f : Label → ℝ) (x : Ambient) :=
  if Graph.vertical x < -2 then Graph.vertical x else Graph.phase 0 J f x

include hp h u v

theorem point {s : ℝ} (hs : s ∈ domain (-2) S) (y : Plane) :
    op (block P) (Φ v.solution.f (s,y)) = Φ u.solution.f (s,op P y) := by
  change op (block P) (Graph.point y (v.solution.f (s,y))) = _
  rw [block_apply,maximal_value hp h u v hs]
  rfl

theorem image_eq (hJ : J ⊆ domain (-2) S) :
    Graph.image J v.solution.f = (op (block P)) ⁻¹' Graph.image J u.solution.f := by
  ext x
  constructor
  · rintro ⟨⟨t,y⟩,ht,rfl⟩
    exact ⟨(t,op P y),⟨ht.1,mem_univ _⟩,(point hp h u v (hJ ht.1) y).symm⟩
  · rintro ⟨⟨t,y⟩,ht,he⟩
    refine ⟨(t,op Pᵀ y),⟨ht.1,mem_univ _⟩,(iso (block_orthogonal hp)).injective ?_⟩
    change op (block P) (Φ v.solution.f (t,op Pᵀ y)) = op (block P) x
    rw [point hp h u v (hJ ht.1),transpose_right hp]
    exact he

theorem phase_eq (hJ : J ⊆ domain (-2) S) :
    EqOn (Graph.phase 0 J v.solution.f) (Graph.phase 0 J u.solution.f ∘ op (block P))
      (Graph.image J v.solution.f) := by
  have hv : J ⊆ domain (-2) T := by rw [← maximal_time hp h u v]; exact hJ
  rintro _ ⟨⟨t,y⟩,ht,rfl⟩
  rw [Function.comp_apply,point hp h u v (hJ ht.1),phase_value u hJ ht.1,phase_value v hv ht.1]

theorem extended_eq (hJ : J ⊆ domain (-2) S) :
    EqOn (extended J v.solution.f) (extended J u.solution.f ∘ op (block P))
      (Graph.image J v.solution.f ∪ {x | Graph.vertical x < -2}) := by
  intro x hx
  have he : Graph.vertical (op (block P) x) = Graph.vertical x := by
    conv_lhs => rw [← Graph.point_split x,block_apply,Graph.vertical_point]
  rw [Function.comp_apply,extended,extended,he]
  split
  · rfl
  · next hn => exact phase_eq hp h u v hJ (hx.resolve_right hn)

end Curvature.Initial.Continuity.Transport
