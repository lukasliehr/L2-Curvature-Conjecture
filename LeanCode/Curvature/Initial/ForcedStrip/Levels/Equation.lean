import Curvature.Initial.ForcedStrip.Levels.Scalar

/-!
# The lapse equation in the original strip variables

Lemma 49.10 (`st:fe062-1:strip-level`), parts (c)–(f). Use the
regular level identities on any open subset of the interior. Here
the level equation, lapse operator, and curvature source are
identified in the Cartesian coordinates of (S3).
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (field form)
open LocalLevels (Data level normalPart)
open Atlas

local notation "I" => 𝓘(ℝ,Ambient)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} {U : Set Ambient} {u : Ambient → ℝ} {s : ℝ}

namespace Levels.Extension

variable (E : Extension F g w U u)
include E

theorem normalPart_eq (k : Field) (hx : x ∈ U) (hs : x ∈ F.S w) :
    normalPart (Local.ambient g) (Local.ambient k) u x =
      form (k x) (F.N g w x) (F.N g w x) := by
  rw [normalPart,E.normal_eq hx hs]
  rfl

theorem ricci_eq (x v z : Ambient) :
    E.data.metric.ricciValue x v z = Chart.ricci (field g) x v z := by
  have ha : OpenPartialHomeomorph.refl Ambient ∈ maximalAtlas I ∞ Ambient :=
    chart_mem_maximalAtlas x
  have H := Bochner.ricci_inChart E.data.metric.toSmoothMetric ha
    (show x ∈ (OpenPartialHomeomorph.refl Ambient).source from trivial) v z
  rw [differential_refl,differential_refl,Temporal.Interior.coefficients_refl] at H
  exact H

theorem phaseSource_eq (h : S1 CL ε g k) (hx : x ∈ U) (hs : x ∈ F.S w) :
    E.data.phaseSource (Local.ambient k) x = F.source g w k x := by
  have hk := Optical.regular_mono (PrefixLevels.k_regular (Local.of_radius h.data))
    (subset_univ U)
  have he : EqOn (normalPart (Local.ambient g) (Local.ambient k) u)
      (fun z => form (k z) (F.N g w z) (F.N g w z)) (U ∩ F.S w) :=
    fun z hz => E.normalPart_eq k hz.1 hz.2
  rw [LocalLevels.Data.phaseSource,E.normSq_eq hx hs,
    E.normalAction_eq hx hs (PrefixLevels.normal_part_smooth E.data hk) he,E.ricci_eq,
    E.normal_eq hx hs]
  rfl

end Levels.Extension

namespace Datum

variable (H : Datum T CL ε g k F)
include H

theorem level_phase (ho : IsOpen U) (hu : U ⊆ F.inside w) (x : Ambient) (hx : x ∈ U) :
    (H.levels ho hu).mean x -
      normalPart (Local.ambient g) (Local.ambient k) (fun y => F.u (y,w)) x =
        1 - LocalLevels.lapse (Local.ambient g) (fun y => F.u (y,w)) x := by
  let E := H.open_extension ho hu
  have hs := (hu hx).1
  exact (congrArg₂ (· - ·) (E.mean_eq hx hs) (E.normalPart_eq k hx hs)).trans
    ((H.equation w x hs).trans (congrArg (1 - ·) (E.lapse_eq hx hs).symm))

theorem lapse_equation (hx : x ∈ F.inside w) : F.L g w (F.a g w) x = F.source g w k x := by
  let U := F.inside w
  let u := fun y => F.u (y,w)
  let E := H.open_extension (F.open_inside w) Subset.rfl
  let p : level U u (u x) := ⟨x,hx,rfl⟩
  have hl : EqOn (LocalLevels.lapse (Local.ambient g) u) (F.a g w) (U ∩ F.S w) :=
    fun _ hy => E.lapse_eq hy.1 hy.2
  have he := (E.data.lapse_equation (u x) p (Local.ambient k)
    (H.level_phase (F.open_inside w) Subset.rfl)).2
  exact (E.phaseOperator_eq H.inverse p hx.1 E.data.smooth_lapse hl).symm.trans
    (he.trans (E.phaseSource_eq H.ambient hx hx.1))

end Datum
end Curvature.Initial.ForcedStrip
