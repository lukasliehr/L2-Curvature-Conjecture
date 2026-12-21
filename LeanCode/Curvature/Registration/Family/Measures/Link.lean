import Curvature.Registration.ReferenceFaces
import Curvature.Bel.Phase.Densities

/-!
# Clock-preserving charts on a reference development

For `st:fm195-2:strip-energy` and `st:a20-low-transfer-masks:balance`,
the area proof uses the same spatial partial diffeomorphism on each
clock fibre, with its differential taken in the original metric.
A measurable readout need invert the chart only over the given cut.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.UnitPhase.Face
open Harmonic (X)
open Temporal (Model)
open Angular (Sphere)
open Coarea NullSetting

local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)

variable {terminal : Bool}

structure Link (R : UnitSlab terminal) (B : Bel.OpticalChart) where
  Y : Model → R.M
  read : R.M → Model
  K : Set Model
  compact : IsCompact K
  sub : K ⊆ B.O
  smooth : ContMDiffOn D₄ A ∞ Y B.O
  metric : ∀ z ∈ B.O, ∀ u v, R.g (Y z) (mfderivWithin D₄ A Y B.O z u)
    (mfderivWithin D₄ A Y B.O z v) = B.g z u v
  clock : ∀ z ∈ B.O, R.τ (Y z) = z.1
  lapse : ∀ z ∈ B.O, B.n z = R.n (Y z)
  measurable : Measurable read
  left : ∀ z ∈ B.O, read (Y z) = z
  right : ∀ p, read p ∈ K → Y (read p) = p
  leaf : ∀ r : R.J, OpenPartialHomeomorph X (R.Slice r)
  leaf_source : ∀ r : R.J, B.spatialSlice r.val ⊆ (leaf r).source
  leaf_smooth : ∀ r, ContMDiffOn S S ∞ (leaf r) (leaf r).source
  leaf_inverse : ∀ r, ContMDiffOn S S ∞ (leaf r).symm (leaf r).target
  leaf_apply : ∀ r : R.J, ∀ x ∈ B.spatialSlice r.val, (leaf r x).val = Y (r.val,x)

namespace Link

variable {R : UnitSlab terminal} {B : Bel.OpticalChart} (T : Link R B)

theorem read_clock {p} (hp : T.read p ∈ T.K) : (T.read p).1 = R.τ p :=
  (T.clock _ (T.sub hp)).symm.trans (congrArg R.τ (T.right p hp))

theorem image_eq : T.Y '' T.K = T.read ⁻¹' T.K := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [mem_preimage,T.left x (T.sub hx)]
    exact hx
  · exact fun h => ⟨_,h,T.right p h⟩

theorem level_compact (Q : Bel.Phase B) (v : ℝ) :
    IsCompact (T.K ∩ Q.level v) := Q.compact_level v T.compact T.sub

end Link
end Curvature.Registration.UnitPhase.Face
