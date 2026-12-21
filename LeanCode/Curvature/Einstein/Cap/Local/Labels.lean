import Curvature.Einstein.Cap.Local.Map

/-!
# Matching the face labels and future unit normals

On the entire face part of the chosen source, the harmonic comparison
is the identity to first order. Cancelling the common nonzero factor
−ε in the polynomial chart derivatives gives the normal identity.

See `st:einstein-b:cap-matching:same-side`.
-/

open Filter Module Set Metric IsManifold Manifold
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Cap

open Sobolev (axis)
open Registration (IsometryOn)
local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)

namespace Local.Comparison

variable {N M P : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M]
    [TopologicalSpace P] [ChartedSpace Half P] [IsManifold R ∞ P] {ε : ℝ}
    {A : Face N M ε} {B : Face N P ε} {p : N}


variable {a : Normal A p} {b : Normal B p} {H : Registration.Gauge.Map}
    (c : Comparison (a.Z.source ∩ b.Z.source) a.G b.G H)
include c

theorem boundary (x : M) (hx : x ∈ c.homeo.source) :
    (R).IsBoundaryPoint x ↔ (R).IsBoundaryPoint (c.homeo x) := by
  let y := extChartAt R (A.j p) x
  let z := a.Z.symm y
  have ht : y ∈ (extChartAt R (A.j p)).target := (extChartAt R _).map_source hx.1
  obtain ⟨hy,hz,hH⟩ := domain (a := a) (b := b) (H := H) hx.2
  have h₁ : a.Z z = y := a.Z.right_inv hy
  have h₂ : extChartAt R (B.j p) (c.homeo x) = b.Z (H z) := c.forward.coordinate x hx
  have h₃ : 0 ≤ b.Z (H z) 0 :=
    (b.side _ hH).mpr ((c.side _ hz).mpr
      ((a.side _ (a.Z.map_target hy)).mp (by rw [a.Z.right_inv hy]; exact target_nonnegative ht)))
  rw [MaximalSlab.face_coordinate hx.1,MaximalSlab.face_coordinate (show c.homeo x ∈ (extChartAt R (B.j p)).source from c.forward.mapsTo x hx),
    h₂]
  change y 0 = 0 ↔ b.Z (H z) 0 = 0
  have he : 0 < b.Z (H z) 0 ↔ 0 < y 0 :=
    (b.strict _ hH).trans ((c.strict _ hz).trans (by
      rw [← a.strict _ (a.Z.map_target hy),h₁]))
  exact ⟨fun h => le_antisymm (not_lt.mp fun ha => (he.mp ha).ne' h) h₃,
    fun h => le_antisymm (not_lt.mp fun ha => (he.mpr ha).ne' h) (target_nonnegative ht)⟩

theorem face_parameter {x : M} (hx : x ∈ c.homeo.source) (hb : (R).IsBoundaryPoint x) :
    ∃ z ∈ H.source, z 0 = 0 ∧ a.Z z = extChartAt R (A.j p) x ∧
      A.j (label p (spacePart z)) = x := by
  obtain ⟨hy,hz,_⟩ := domain (a := a) (b := b) (H := H) hx.2
  let z := a.Z.symm (extChartAt R (A.j p) x)
  have he : a.Z z = extChartAt R (A.j p) x := a.Z.right_inv hy
  have ht : a.Z z 0 = 0 := by rw [he]; exact (MaximalSlab.face_coordinate hx.1).mp hb
  have h₀ : z 0 = 0 := le_antisymm ((a.side _ (a.Z.map_target hy)).mp ht.ge)
    (not_lt.mp fun h => ((a.strict _ (a.Z.map_target hy)).mpr h).ne' ht)
  refine ⟨z,hz,h₀,he,?_⟩
  apply (extChartAt R (A.j p)).injOn (a.label_source z (a.Z.map_target hy)) hx.1
  exact (a.face _ (a.Z.map_target hy) h₀).symm.trans he

theorem source_boundary : c.homeo.source ∩ (R).boundary M ⊆ range A.j := by
  intro x hx
  obtain ⟨z,_,_,_,he⟩ := c.face_parameter hx.1 hx.2
  exact ⟨_,he⟩

theorem face_formula {x : N} (hx : A.j x ∈ c.homeo.source) :
    ∃ z ∈ H.source, z 0 = 0 ∧ label p (spacePart z) = x ∧
      a.Z z = extChartAt R (A.j p) (A.j x) ∧ c.homeo (A.j x) = B.j x := by
  obtain ⟨z,hz,h₀,he,hl⟩ := c.face_parameter hx (A.boundary x)
  have hl' := A.embedding.injective hl
  have ha := (c.source hz).1
  have hb := (c.source hz).2
  refine ⟨z,hz,h₀,hl',he,?_⟩
  apply (extChartAt R (B.j p)).injOn (c.forward.mapsTo _ hx)
    (by rw [← hl']; exact b.label_source _ hb)
  refine (c.forward.coordinate _ hx).trans ?_
  change b.Z (H (a.Z.symm _)) = _
  rw [← he,a.Z.left_inv ha,c.fixes _ hz h₀,b.face _ hb h₀,hl']

theorem labels (x : N) (hx : A.j x ∈ c.homeo.source) : c.homeo (A.j x) = B.j x := by
  obtain ⟨_,_,_,_,_,he⟩ := c.face_formula hx
  exact he

theorem normal (x : N) (hx : A.j x ∈ c.homeo.source) :
    mfderiv R R c.homeo (A.j x) (A.T x) = B.T x := by
  obtain ⟨z,hz,h₀,hl,he,hf⟩ := c.face_formula hx
  have ha := (c.source hz).1
  have hb := (c.source hz).2
  have h₁ : fderiv ℝ a.Z z (axis 0) = -ε • chartD R (A.j p) (A.j x) (A.T x) := by
    rw [a.normal z ha h₀,hl]
  have h₂ : fderiv ℝ b.Z z (axis 0) = -ε • chartD R (B.j p) (B.j x) (B.T x) := by
    rw [b.normal z hb h₀,hl]
  have h₃ : fderiv ℝ (coordinate a b H) (extChartAt R (A.j p) (A.j x))
      (fderiv ℝ a.Z z (axis 0)) = fderiv ℝ b.Z z (axis 0) := by
    rw [c.derivative _ hx.2,← he,a.Z.left_inv ha,c.fixes _ hz h₀,
      c.differential _ hz h₀,ContinuousLinearMap.id_apply]
    have hi : fderiv ℝ a.Z.symm (a.Z z) (fderiv ℝ a.Z z (axis 0)) = axis 0 :=
      Transfer.derivative_inverse (f := a.Z.symm) a.inverse a.smooth ha (axis 0)
    rw [hi]
  rw [h₁,h₂,map_smul] at h₃
  have hε : -ε ≠ 0 := by rcases A.sign with h|h <;> simp [h]
  have h₄ := smul_right_injective X hε h₃
  have h₅ : chartD R (B.j p) (c.homeo (A.j x)) (mfderiv R R c.homeo (A.j x) (A.T x)) =
      chartD R (B.j p) (B.j x) (B.T x) := (c.forward.derivative hx _).symm.trans h₄
  have hm : B.j x ∈ (extChartAt R (B.j p)).source := hf ▸ c.forward.mapsTo _ hx
  apply (chartD_invertible R hm).injective
  rwa [hf] at h₅

end Local.Comparison
end Curvature.Einstein.Cap
