import Curvature.Bel.LevelCoordinate.Product
import Curvature.Sobolev.SchwartzCoordinates

/-!
# Keeping the other spatial coordinates fixed

For `st:fm021-2:level-coordinate` the splitting inserts the new
coordinate at the chosen index. In the case of a separate parameter
the latter is retained as the first free coordinate.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel.LevelCoordinate

open Sobolev (Domain axis)
variable {n : ℕ}

def insert (i : Fin (n+1)) : (ℝ × Domain n) ≃L[ℝ] Domain (n+1) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun z := WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i z.1 z.2.ofLp)
    invFun z := (z i,WithLp.toLp 2 (fun j => z (i.succAbove j)))
    left_inv := by
      intro z
      ext <;> simp
    right_inv := by
      intro z
      ext j
      cases j using Fin.succAboveCases i <;> simp
    map_add' := by
      intro z w
      ext j
      cases j using Fin.succAboveCases i <;> simp
    map_smul' := by
      intro r z
      ext j
      cases j using Fin.succAboveCases i <;> simp }

theorem insert_axis (i : Fin (n+1)) : insert i (1,0) = axis i := by
  ext j
  change Fin.insertNth (α := fun _ => ℝ) i 1 0 j = (Pi.single i (1:ℝ) : Fin (n+1) → ℝ) j
  cases j using Fin.succAboveCases i <;> simp

theorem nonzero_axis {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : Domain n →L[ℝ] V} (h : L ≠ 0) : ∃ i, L (axis i) ≠ 0 := by
  by_contra! hz
  apply h
  ext1 x
  conv_lhs => rw [← Sobolev.sum_coord_axis x]
  simp [hz]

theorem coordinate {U : Set (Domain (n+1))} {f : Domain (n+1) → ℝ} {p : Domain (n+1)}
    (ho : IsOpen U) (hp : p ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hn : fderiv ℝ f p ≠ 0) :
    ∃ (i : Fin (n+1)) (C : Chart 𝓘(ℝ,Domain (n+1)) (Domain n) p U f),
      (∀ z ∈ C.e.source, ∀ j, (C.e z).2 j = z (i.succAbove j)) ∧
      ∀ t, volume {z ∈ C.e.source | f z = t} = 0 := by
  obtain ⟨i,hi⟩ := nonzero_axis hn
  obtain ⟨C,h⟩ := split (insert i) ho hp hf (by rwa [insert_axis])
  exact ⟨i,C,fun z hz j => congrArg (fun x : Domain n => x j) (h z hz),
    level_null volume (insert i) C⟩

def insertSpatial (i : Fin (n+1)) :
    (ℝ × ℝ × Domain n) ≃L[ℝ] (ℝ × Domain (n+1)) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun z := (z.2.1,insert i (z.1,z.2.2))
    invFun z := (((insert i).symm z.2).1,z.1,((insert i).symm z.2).2)
    left_inv := by intro z; simp
    right_inv := by intro z; simp
    map_add' := by
      intro z w
      exact Prod.ext rfl (map_add (insert i) (z.1,z.2.2) (w.1,w.2.2))
    map_smul' := by
      intro r z
      exact Prod.ext rfl (map_smul (insert i) r (z.1,z.2.2)) }

theorem spatial {U : Set (ℝ × Domain (n+1))} {f : ℝ × Domain (n+1) → ℝ}
    {p : ℝ × Domain (n+1)} (ho : IsOpen U) (hp : p ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    {i : Fin (n+1)} (hn : fderiv ℝ f p (0,axis i) ≠ 0) :
    ∃ C : Chart 𝓘(ℝ,ℝ × Domain (n+1)) (ℝ × Domain n) p U f,
      (∀ z ∈ C.e.source, (C.e z).2.1 = z.1 ∧ ∀ j, (C.e z).2.2 j = z.2 (i.succAbove j)) ∧
      ∀ t, volume {z ∈ C.e.source | f z = t} = 0 := by
  letI : (volume : Measure (ℝ × Domain (n+1))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have he : insertSpatial i (1,0) = (0,axis i) := Prod.ext rfl (insert_axis i)
  obtain ⟨C,h⟩ := split (insertSpatial i) ho hp hf (by rwa [he])
  refine ⟨C,fun z hz => ?_,level_null volume (insertSpatial i) C⟩
  rw [h z hz]
  exact ⟨rfl,fun _ => rfl⟩

end Curvature.Bel.LevelCoordinate
