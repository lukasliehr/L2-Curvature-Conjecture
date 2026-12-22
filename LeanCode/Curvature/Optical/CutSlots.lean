import Curvature.Optical.CutSlots.Fibre
import Curvature.Optical.Cut

/-!
# Vacuum contractions in optical cut bases

The two cases of `st:ff098-1:slots` use the intrinsic area on the
surface. The cap identities hold in *every* positive product chart,
with the curvature computed by the closed-cylinder jets. The theorem
`CutLevel.extend_basis` applies to every such orthonormal basis.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

open NormalFoliation OrientedVolume Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

namespace Negative.Cut

variable {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    {f : Negative a O} {t : I} {v : ℝ} (K : f.Cut t v)
    (p : (f.cutLevel t).level v)

theorem basis :
    ∃ e : Basis (Fin 2) ℝ ((f.cutLevel t).tangent p), K.PositiveFrame p e := by
  letI := tangent_finite A (t,p.val)
  exact (f.cutLift t p).oriented_basis (K.orientation.fibre (t,p.val))

theorem slots {e : Basis (Fin 2) ℝ ((f.cutLevel t).tangent p)} (he : K.PositiveFrame p e) :
    letI := tangent_finite A (t,p.val)
    CutLevel.Slots (f.screen.fibre (t,p.val)) (K.orientation.fibre (t,p.val))
      (a.smooth.curvatureTensor (t,p.val)) (fun i => ((f.cutLift t p).e (e i)).val) := by
  letI := tangent_finite A (t,p.val)
  exact (f.cutLift t p).slots (e := e) he (f.weyl _)

end Negative.Cut

namespace ClosedData.Cut

variable {a c t v : ℝ} {d : ClosedData a c E M} {ht : t ∈ Icc a c} (K : d.Cut ht v)
    (p : (d.cutLevel ht).level v) {χ : OpenPartialHomeomorph M E}

theorem basis :
    ∃ e : Basis (Fin 2) ℝ ((d.cutLevel ht).tangent p), K.PositiveFrame p e := by
  letI := tangent_finite S p.val
  exact (d.cutLift ht p).oriented_basis (K.orientation.fibre (t,p.val))

theorem slots (hχ : χ ∈ maximalAtlas S ∞ M)
    (hx : p.val ∈ χ.source) (ho : K.PositiveChart p hχ hx)
    {e : Basis (Fin 2) ℝ ((d.cutLevel ht).tangent p)} (he : K.PositiveFrame p e) :
    CutLevel.Slots (d.screenIn hχ (d.cut_mem ht p) hx)
      (timeFirst K.orientation.basis).orientation (d.tensorIn χ (coords χ (t,p.val)))
      (fun i => ((d.cutLiftIn ht p hχ hx).e (e i)).val) := by
  refine (d.cutLiftIn ht p hχ hx).slots (e := e) ⟨he.1,?_⟩
    (d.tensorIn_vacuum hχ (d.cut_mem ht p) hx)
  rw [← K.ε_in_chart p hχ hx ho]
  exact he.2

end ClosedData.Cut
end Curvature.Optical
