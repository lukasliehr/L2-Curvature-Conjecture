import Curvature.Optical.Contraction
import Curvature.Optical.ClosedData.Coefficients

/-!
# Raising a screen slot and decomposing the curvature at a cap

The screen part of the derivative of L is exactly the γ-dual of the
first slot of χ. Both the domain and codomain of this operation are
the actual screen plane. Pairing R(X,L)T with Y splits into the two
null contractions, with the factor one half also on the mixed term.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Atlas Coarea
open Chart (Form Lin)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) {χ : OpenPartialHomeomorph M E}
    {p : ℝ × M} {q : times a c × M}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "D" => ℝ × E
local notation "W" => cylinder a c E

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def chiSharpIn (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) :
    Module.End ℝ (d.screenIn hχ hp hx).plane :=
  (d.screenIn_valid hχ hp hx).project.comp
    ((d.covIn χ (d.LIn χ) (coords χ p)).toLinearMap.comp (d.screenIn hχ hp hx).plane.subtype)

theorem chiSharpIn_pair (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source)
    (u v : (d.screenIn hχ hp hx).plane) :
    (d.screenIn hχ hp hx).gamma (d.chiSharpIn hχ hp hx u) v =
      d.chiIn χ (coords χ p) u.val v.val := by
  rw [Screen.gamma_apply,chiSharpIn,LinearMap.comp_apply,Screen.Valid.project_coe,
    Screen.proj_pair,chiIn_apply,d.projIn_eq hχ hp hx,d.projIn_eq hχ hp hx,
    Screen.proj_eq _ u.property,Screen.proj_eq _ v.property]
  rfl

theorem kP_chiSharpIn (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) (u v : (d.screenIn hχ hp hx).plane) :
    let z := coords χ p
    d.kPIn χ z (d.chiSharpIn hχ hp hx u).val v.val =
      d.kPIn χ z (d.covIn χ (d.LIn χ) z u.val) v.val := by
  dsimp only
  rw [kPIn_apply,kPIn_apply,d.projIn_eq hχ hp hx,
    Screen.proj_eq _ (d.chiSharpIn hχ hp hx u).property]
  rfl

def alphaIn (χ : OpenPartialHomeomorph M E) (z u v : D) : ℝ :=
  Bel.value (d.tensorIn χ z) (d.LIn χ z) u (d.LIn χ z) v

theorem mixed_timeIn (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source)
    (o : Orientation ℝ D Slot) (u v : (d.screenIn hχ hp hx).plane) :
    let z := coords χ p
    d.metricIn χ z (d.curvatureOpIn χ z u.val (d.LIn χ z) (d.TIn χ z)) v.val =
      (1/2) * (d.alphaIn χ z u.val v.val +
        Contraction.curvatureMap (d.screenIn hχ hp hx) o (d.rhoIn χ z) (d.sigmaIn hχ hp hx o) u v) := by
  let z := coords χ p
  have he : d.LIn χ z + d.BIn χ z = d.TIn χ z + d.TIn χ z := by
    simp [LIn,BIn,TIn]
  have h := congrArg (fun w => d.metricIn χ z (d.curvatureOpIn χ z u.val (d.LIn χ z) w) v.val) he
  obtain ⟨hb,hl⟩ := d.curvature_contraction hχ hp hx o u v
  simp only [map_add,add_apply] at h
  dsimp only [alphaIn]
  change d.metricIn χ z (d.curvatureOpIn χ z u.val (d.LIn χ z) (d.TIn χ z)) v.val = _
  linarith only [h,hb,hl]

end Curvature.Optical.ClosedData
