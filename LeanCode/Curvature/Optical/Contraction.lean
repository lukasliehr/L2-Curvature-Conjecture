import Curvature.Optical.ClosedData.Curvature
import Curvature.Optical.ClosedData.Screen
import Curvature.Optical.Contraction.Interior
import Curvature.Optical.Contraction.Orientation

/-!
# Curvature contractions at every point of the closed optical phase

Lemma 72.12 (`st:fd096-1:curvature-contraction`). The result holds
throughout the phase domain, in particular on every broad face.
No choice of parallel frame is needed. The screen is the simultaneous
kernel of the two label differentials and the curvature operator is
that of any smooth metric representative at the point.
-/

open Module Set Manifold IsManifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.ClosedData

open Contraction (curvatureMap)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) {χ : OpenPartialHomeomorph M E} {p : ℝ × M}

local notation "S" => 𝓘(ℝ,E)
local notation "D" => ℝ × E

def rhoIn (χ : OpenPartialHomeomorph M E) (z : ℝ × E) : ℝ :=
  (1/4) * Bel.value (d.tensorIn χ z) (d.BIn χ z) (d.LIn χ z) (d.BIn χ z) (d.LIn χ z)

def sigmaIn (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source)
    (o : Orientation ℝ D Slot) : ℝ :=
  let z := coords χ p
  let F := Bel.leftDual (d.flatIn hχ hp hx) o (d.tensorIn χ z)
  (1/4) * Bel.value F (d.BIn χ z) (d.LIn χ z) (d.BIn χ z) (d.LIn χ z)

theorem tensorIn_vacuum (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) :
    Bel.IsWeyl (d.flatIn hχ hp hx) (d.tensorIn χ (coords χ p)) := by
  have hs := d.screenIn_valid hχ hp hx
  have h := hs.ortho
  rw [d.interior.dimension_four] at h
  obtain ⟨e,he⟩ := h
  obtain ⟨b,hb,_⟩ := Contraction.adapted hs he d.interior.dimension_four
  exact d.tensorIn_weyl hχ hp.1 hx rfl hb

theorem curvature_contraction (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) (o : Orientation ℝ D Slot)
    (x y : (d.screenIn hχ hp hx).plane) :
    let z := coords χ p
    d.metricIn χ z (d.curvatureOpIn χ z x.val (d.LIn χ z) (d.BIn χ z)) y.val =
      curvatureMap (d.screenIn hχ hp hx) o (d.rhoIn χ z) (d.sigmaIn hχ hp hx o) x y ∧
    d.metricIn χ z (d.curvatureOpIn χ z x.val (d.LIn χ z) (d.LIn χ z)) y.val =
      Bel.value (d.tensorIn χ z) (d.LIn χ z) x.val (d.LIn χ z) y.val := by
  let s := d.screenIn hχ hp hx
  let z := coords χ p
  have hs := d.screenIn_valid hχ hp hx
  obtain ⟨e,he,ho⟩ := hs.oriented_basis d.interior.dimension_four o
  have h := Contraction.contraction hs he d.interior.dimension_four ho
    (d.tensorIn_vacuum hχ hp hx) x y
  have hl : s.T + s.N = d.LIn χ z := by
    simp [s,screenIn,TIn,LIn,z]
  have hb : s.T - s.N = d.BIn χ z := by
    simp [s,screenIn,TIn,BIn,z]
  dsimp only [s] at hl hb
  simp only [Contraction.scalar,hl,hb] at h
  dsimp only
  rw [← d.tensorIn_apply,← d.tensorIn_apply]
  exact h

end Curvature.Optical.ClosedData
